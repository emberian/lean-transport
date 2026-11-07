import Transport.Worker

/-!
# The driver: the change's reach, in dependency order, in parallel

Given the Lean root and the changed files, the driver reads every module header in the tree, takes
the reverse-dependency closure of the changed modules, and runs one worker per module in
topological order (at most `jobs` at once). Each worker sees the shadow olean directory first on
its search path, so it elaborates against the CHANGED and REPAIRED upstream. A module whose header
cannot be processed blocks its dependents instead of letting them silently load a stale lake olean.
-/

namespace Transport
open Lean System

/-- Every `.lean` file under `root`, skipping `.lake`, dot-directories and lake build output. -/
partial def leanFiles (root : FilePath) (skip : FilePath) : IO (Array FilePath) := do
  let mut out := #[]
  for e in ← root.readDir do
    let n := e.fileName
    if n.startsWith "." || n == "build" then continue
    if ← e.path.isDir then
      if (← IO.FS.realPath e.path) == skip then continue
      out := out ++ (← leanFiles e.path skip)
    else if e.path.extension == some "lean" && n != "lakefile.lean" then out := out.push e.path
  return out

def modOf (root file : FilePath) : Name :=
  let rel := (file.toString.drop (root.toString.length + 1)).copy
  let rel := (rel.dropEnd 5).copy
  rel.splitOn "/" |>.foldl (fun n s => Name.str n s) .anonymous

structure Graph where
  files : Std.HashMap Name FilePath := {}
  imports : Std.HashMap Name (Array Name) := {}

def readGraph (root skip : FilePath) : IO Graph := do
  let mut g : Graph := {}
  for f in ← leanFiles root skip do
    let m := modOf root f
    g := { g with files := g.files.insert m f }
  for (m, f) in g.files.toList do
    let text ← IO.FS.readFile f
    let (imps, _, _) ← Elab.parseImports text f.toString
    let local_ := imps.filterMap fun i => if g.files.contains i.module then some i.module else none
    g := { g with imports := g.imports.insert m local_ }
  return g

/-- The changed modules and everything in the tree that imports them, transitively. -/
def closure (g : Graph) (seeds : Array Name) : Std.HashSet Name := Id.run do
  let mut rdeps : Std.HashMap Name (Array Name) := {}
  for (m, is) in g.imports.toList do
    for i in is do rdeps := rdeps.insert i ((rdeps.getD i #[]).push m)
  let mut seen : Std.HashSet Name := {}
  let mut stack := seeds.toList
  while true do
    match stack with
    | [] => break
    | m :: rest =>
      stack := rest
      if seen.contains m then continue
      seen := seen.insert m
      stack := (rdeps.getD m #[]).toList ++ stack
  return seen

structure DCfg where
  root : FilePath
  out : FilePath
  changed : Array FilePath
  jobs : Nat := 8
  workerArgs : Array String := #[]
  apply : Bool := false
  only : Option (Array Name) := none

def oleanPath (out : FilePath) (m : Name) : FilePath :=
  (m.components.foldl (fun p c => p / c.toString) (out / "olean")).addExtension "olean"

def reportPath (out : FilePath) (m : Name) : FilePath := out / "reports" / (m.toString ++ ".json")

/-- Lean resolves a module by the first search-path entry holding its ROOT PACKAGE directory
(`findWithExt`), so a shadow directory holding `Dregg2/` hides every `Dregg2.*` olean that is not in
it. The shadow therefore gets a symlink to the base olean of every module of a touched package that
the change does NOT reach. Reached modules are never linked: their workers write fresh files, and
writing through a link would corrupt the base build. -/
def linkFarm (out : FilePath) (sp : System.SearchPath) (g : Graph) (reach : Std.HashSet Name) : IO Unit := do
  let roots : Std.HashSet Name := reach.fold (fun s m => s.insert m.getRoot) {}
  let mut n := 0
  for (m, _) in g.files.toList do
    if reach.contains m || !roots.contains m.getRoot then continue
    let some (src : FilePath) ← Lean.SearchPath.findModuleWithExt sp "olean" m | continue
    let dst := oleanPath out m
    if ← dst.pathExists then continue
    if let some d := dst.parent then IO.FS.createDirAll d
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", src.toString, dst.toString] }
    n := n + 1
  IO.println s!"transport: linked {n} unreached base oleans into the shadow"

def runDriver (c : DCfg) : IO UInt32 := do
  let root ← IO.FS.realPath c.root
  IO.FS.createDirAll c.out
  let g ← readGraph root (← IO.FS.realPath c.out)
  let seeds ← c.changed.filterMapM fun f => do
    let f ← IO.FS.realPath (if f.isAbsolute then f else root / f)
    let m := modOf root f
    return if g.files.contains m then some m else none
  let reach := closure g seeds
  IO.println s!"transport: {g.files.size} modules in the tree; {seeds.size} changed; {reach.size} reached"
  IO.FS.createDirAll (c.out / "olean"); IO.FS.createDirAll (c.out / "reports")
  let base := (← IO.getEnv "LEAN_PATH").getD ""
  linkFarm c.out (System.SearchPath.parse base) g reach
  let lp := (c.out / "olean").toString ++ (if base.isEmpty then "" else ":" ++ base)
  let app ← IO.appPath
  -- Kahn over the reached set
  let mut pending : Std.HashMap Name Nat := {}
  for m in reach.toList do
    pending := pending.insert m ((g.imports.getD m #[]).filter reach.contains).size
  let mut rdeps : Std.HashMap Name (Array Name) := {}
  for m in reach.toList do
    for i in (g.imports.getD m #[]).filter reach.contains do
      rdeps := rdeps.insert i ((rdeps.getD i #[]).push m)
  let mut ready : Array Name := (pending.toList.filter (·.2 == 0)).map (·.1) |>.toArray
  let mut running : Array (Name × Task (Except IO.Error UInt32)) := #[]
  let mut blocked : Std.HashSet Name := {}
  let mut finished := 0
  let t0 ← IO.monoMsNow
  while !ready.isEmpty || !running.isEmpty do
    while running.size < c.jobs && !ready.isEmpty do
      let m := ready.back!
      ready := ready.pop
      let f := g.files.get! m
      let rel := (f.toString.drop (root.toString.length + 1)).copy
      let args := #["worker", m.toString, f.toString, (oleanPath c.out m).toString,
        (reportPath c.out m).toString, (c.out / "patched" / rel).toString] ++ c.workerArgs
      let t ← IO.asTask (prio := .dedicated) do
        let child ← IO.Process.spawn { cmd := app.toString, args, env := #[("LEAN_PATH", some lp)], stdout := .inherit, stderr := .inherit }
        child.wait
      running := running.push (m, t)
    let tagged := (running.mapIdx fun i (_, t) => t.map (sync := true) fun a => (i, a)).toList
    let some (idx, res) ← (if h : 0 < tagged.length then some <$> IO.waitAny tagged h else pure none) | break
    let m := running[idx]!.1
    running := running.eraseIdx! idx
    finished := finished + 1
    let rc : UInt32 := match res with | .ok rc => rc | .error _ => 255
    let ok ← if rc == 0 then (oleanPath c.out m).pathExists else pure false
    let el := ((← IO.monoMsNow) - t0) / 1000
    IO.println s!"[{finished}/{reach.size} {el}s] {m}{if ok then "" else s!" (no olean, rc {rc}: dependents blocked)"}"
    -- settle `m`, and transitively every dependent that a failure blocks
    let mut settle : List (Name × Bool) := [(m, ok)]
    while true do
      match settle with
      | [] => break
      | (x, xok) :: rest =>
        settle := rest
        for d in rdeps.getD x #[] do
          if !xok then blocked := blocked.insert d
          let k := pending.getD d 1 - 1
          pending := pending.insert d k
          if k == 0 then
            if blocked.contains d then settle := (d, false) :: settle
            else ready := ready.push d
  -- aggregate
  let mut reports : Array ModuleReport := #[]
  for m in reach.toList do
    let p := reportPath c.out m
    if ← p.pathExists then
      match Json.parse (← IO.FS.readFile p) >>= fromJson? with
      | .ok (r : ModuleReport) => reports := reports.push r
      | .error e => IO.eprintln s!"transport: bad report {p}: {e}"
  reports := reports.qsort (·.module < ·.module)
  let census := Json.mkObj [("reached", toJson reach.size),
    ("blocked", toJson (blocked.toList.map toString)), ("modules", toJson reports)]
  IO.FS.writeFile (c.out / "census.json") census.compress
  let cnt (s : Status) := reports.foldl (· + ·.count s) 0
  let summary := s!"reached {reach.size} modules ({reports.size} elaborated, {blocked.size} blocked, " ++
    s!"{(reports.filter (·.headerError.isSome)).size} header errors); commands: " ++
    s!"closed {cnt .closed}, broken {cnt .broken}, repaired {cnt .repaired}, retyped {cnt .retyped}, " ++
    s!"rewritten {cnt .rewritten}, residual {cnt .residual}"
  IO.println s!"transport: {summary}"
  let mut md := s!"# transport census\n\n{summary}\n\n"
  for r in reports do
    let touched := r.records.filter (·.touched)
    if touched.isEmpty && r.headerError.isNone then continue
    md := md ++ s!"## {r.module}  ({r.file})\n\n"
    if let some h := r.headerError then md := md ++ s!"header error: {h}\n\n"
    for x in touched do
      md := md ++ s!"- **{x.status.label}** `{x.name}` ({x.kind}) l.{x.line}-{x.endLine}\n"
      for e in x.edits do
        md := md ++ s!"  - {e.strategy}: `{e.old.take 300}` -> `{e.new.take 300}`\n"
      if x.status == .residual || x.status == .broken then
        for d in x.errors do
          md := md ++ s!"  - l.{d.line}:{d.col}\n\n```\n{(d.text.take 1500).copy}\n```\n"
    md := md ++ "\n"
  IO.FS.writeFile (c.out / "census.md") md
  if c.apply then
    for r in reports do
      if r.patched then
        let rel := (r.file.drop (root.toString.length + 1)).copy
        let src := c.out / "patched" / rel
        IO.FS.writeFile r.file (← IO.FS.readFile src)
        IO.println s!"transport: applied {rel}"
  return if cnt .residual + cnt .broken == 0 && blocked.isEmpty then 0 else 1

end Transport
