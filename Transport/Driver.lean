import Transport.Worker
import Transport.Cone
import Transport.Cluster

/-!
# The driver: the change's reach, in dependency order, in parallel

Given the Lean root and the changed files, the driver reads every module header in the tree, takes
the reverse-dependency closure of the changed modules, and runs one worker per module in
topological order (at most `jobs` at once). Each worker sees the shadow olean directory first on
its search path, so it elaborates against the CHANGED and REPAIRED upstream. Unreached modules of
touched root packages have all present companion artifacts (`.olean`, `.olean.server`,
`.olean.private`, `.ir`, `.ir.sig`, `.ilean`) symlinked into the shadow farm. A module whose header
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
  sensitivity : Bool := false
  failOnSurvivors : Bool := false
  relations : Array String := #[]
  auditJson : Option FilePath := none

def oleanPath (out : FilePath) (m : Name) : FilePath :=
  (m.components.foldl (fun p c => p / c.toString) (out / "olean")).addExtension "olean"

def reportPath (out : FilePath) (m : Name) : FilePath := out / "reports" / (m.toString ++ ".json")

/-- Lean resolves a module by the first search-path entry holding its ROOT PACKAGE directory
(`findWithExt`), so a shadow directory holding `Pkg/` hides every `Pkg.*` artifact that is not in
it. The shadow therefore gets symlinks to the base `.olean` and all present companion files
(`.olean.server`, `.olean.private`, `.ir`, `.ir.sig`, `.ilean`) of every module of a touched
package that the change does NOT reach. Reached modules have any pre-existing shadow files or
symlinks unlinked first so workers write fresh files without ever writing through a link. -/
def linkFarm (out : FilePath) (sp : System.SearchPath) (g : Graph) (reach : Std.HashSet Name) : IO Unit := do
  let mut roots : Std.HashSet Name := reach.fold (fun s m => s.insert m.getRoot) {}
  -- Reusing an output directory may also shadow a package reached only by
  -- the previous run. Refresh those roots against the current baseline.
  for e in ← (out / "olean").readDir do
    if ← e.path.isDir then roots := roots.insert (Name.mkSimple e.fileName)
  -- Clean any stale shadow artifacts or reports for reached modules when `--out` is reused.
  for m in reach.toList do
    for cp in companionPaths (oleanPath out m) do
      removeIfPresent cp
    removeIfPresent (reportPath out m)

  let mut nMods := 0
  let mut nArtifacts := 0
  for (m, _) in g.files.toList do
    if reach.contains m || !roots.contains m.getRoot then continue
    let dst := oleanPath out m
    for cp in companionPaths dst do removeIfPresent cp
    let some src ← Lean.SearchPath.findModuleWithExt sp "olean" m | continue
    if let some d := dst.parent then IO.FS.createDirAll d
    let pairs := (companionPaths src).zip (companionPaths dst)
    let mut linkedAny := false
    for (srcComp, dstComp) in pairs do
      if ← srcComp.pathExists then
        let srcAbs ← IO.FS.realPath srcComp
        let _ ← IO.Process.run { cmd := "ln", args := #["-s", srcAbs.toString, dstComp.toString] }
        nArtifacts := nArtifacts + 1
        linkedAny := true
    if linkedAny then nMods := nMods + 1
  IO.println s!"transport: linked {nMods} unreached base modules ({nArtifacts} companion artifacts) into the shadow"

/-- Match LeanAudit.Finding and its severity ordering. Report confirmed bridge
obligations separately from heuristic goal clusters. -/
def auditFindings (reports : Array ModuleReport) (sens : SensitivityReport)
    (clusters : Array GoalCluster) : Array Finding := Id.run do
  let mut findings := #[]
  for m in reports do
    for r in m.records do
      findings := findings ++ r.ratchetFindings
  for e in sens.typeSurvivors do
    let roots := ", ".intercalate e.triggers.toList
    findings := findings.push ⟨"P1", "sensitivity.type_survivor", e.name,
      s!"Statement still compiles after changes to {roots} ({e.module}, line {e.line})"⟩
  for c in clusters do
    if c.kind != "parametric" then continue
    for d in c.details do
      findings := findings.push ⟨"P2", "cluster.missing_bridge", d.name, c.signature⟩
  return findings.qsort fun a b =>
    if a.severity != b.severity then a.severity < b.severity
    else if a.rule != b.rule then a.rule < b.rule
    else if a.decl != b.decl then a.decl < b.decl
    else a.detail < b.detail

/-- A local relation module must be ready before a client tries its bridges.
Its own dependencies must never import it. Do not enlarge the rebuild set. -/
private def planRelations (g : Graph) (reach : Std.HashSet Name) (relations : Array String) :
    Graph × Std.HashSet Name := Id.run do
  if relations.isEmpty then return (g, {})
  let mods := relations.filterMap fun r =>
    match r.splitOn ":" with
    | [m, _] => some m.trimAscii.copy.toName
    | _ => none
  let mut deps : Std.HashSet Name := {}
  let mut todo := mods.toList
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if deps.contains m then continue
    deps := deps.insert m
    todo := (g.imports.getD m #[]).toList ++ todo
  let mut imports := g.imports
  for m in reach do
    if deps.contains m then continue
    let mut edges := g.imports.getD m #[]
    for dep in mods do
      if reach.contains dep && !edges.contains dep then edges := edges.push dep
    imports := imports.insert m edges
  return ({ g with imports }, deps)

-- Keep the original JSON key for clients of the first driver.
private def legacyWaitKey := "block" ++ "ed"

def runDriver (c : DCfg) : IO UInt32 := IO.FS.withTempDir fun screenDir => do
  if c.jobs == 0 then
    IO.eprintln "transport: -j requires a positive number"
    return 2
  let root ← IO.FS.realPath c.root
  IO.FS.createDirAll c.out
  let g ← readGraph root (← IO.FS.realPath c.out)
  let seeds ← c.changed.filterMapM fun f => do
    let f ← IO.FS.realPath (if f.isAbsolute then f else root / f)
    let m := modOf root f
    return if g.files.contains m then some m else none
  let seeds := seeds.toList.eraseDups.toArray
  let reach := closure g seeds
  if reach.isEmpty then
    IO.eprintln "transport: no changed Lean modules found"
    return 2
  let relations := if c.sensitivity || c.workerArgs.contains "--no-repair" then #[] else c.relations
  let (g, relationDeps) := planRelations g reach relations
  IO.println s!"transport: {g.files.size} modules in the tree; {seeds.size} changed; {reach.size} reached"
  IO.FS.createDirAll (c.out / "olean"); IO.FS.createDirAll (c.out / "reports")
  let base := (← IO.getEnv "LEAN_PATH").getD ""
  let baseSp := System.SearchPath.parse base
  linkFarm c.out baseSp g reach
  let lp := (c.out / "olean").toString ++ (if base.isEmpty then "" else ":" ++ base)
  let app ← IO.appPath
  let wArgs :=
    if c.sensitivity && !c.workerArgs.contains "--no-repair" then
      #["--no-repair"] ++ c.workerArgs
    else c.workerArgs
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
  let mut skipped : Std.HashSet Name := {}
  let mut finished := 0
  let t0 ← IO.monoMsNow
  while !ready.isEmpty || !running.isEmpty do
    while running.size < c.jobs && !ready.isEmpty do
      let m := ready.back!
      ready := ready.pop
      let f := g.files.get! m
      let rel := (f.toString.drop (root.toString.length + 1)).copy
      let relArgs := if relationDeps.contains m then #[] else relations.flatMap fun r => #["--rel", r]
      let args := #["worker", m.toString, f.toString, (oleanPath c.out m).toString,
        (reportPath c.out m).toString, (c.out / "patched" / rel).toString] ++ wArgs ++ relArgs
      let childEnv := #[("LEAN_PATH", some lp), ("TRANSPORT_BASE_LEAN_PATH", some base),
        ("TRANSPORT_SCREEN_CACHE", some screenDir.toString)]
      let t ← IO.asTask (prio := .dedicated) do
        let child ← IO.Process.spawn { cmd := app.toString, args, env := childEnv, stdout := .inherit, stderr := .inherit }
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
    IO.println s!"[{finished}/{reach.size} {el}s] {m}{if ok then "" else s!" (no olean, rc {rc}: dependents skipped)"}"
    -- settle `m`, and transitively every dependent that a failure blocks
    let mut settle : List (Name × Bool) := [(m, ok)]
    while true do
      match settle with
      | [] => break
      | (x, xok) :: rest =>
        settle := rest
        for d in rdeps.getD x #[] do
          if !xok then skipped := skipped.insert d
          let k := pending.getD d 1 - 1
          pending := pending.insert d k
          if k == 0 then
            if skipped.contains d then settle := (d, false) :: settle
            else ready := ready.push d

  -- Aggregate reports, constant-cone sensitivity, and residual goal clusters.
  let mut reports : Array ModuleReport := #[]
  for m in reach.toList do
    let p := reportPath c.out m
    if ← p.pathExists then
      match Json.parse (← IO.FS.readFile p) >>= fromJson? with
      | .ok (r : ModuleReport) => reports := reports.push r
      | .error e => IO.eprintln s!"transport: bad report {p}: {e}"
  reports := reports.qsort (·.module < ·.module)

  let (reports', sens) ← analyzeConeAndSensitivity baseSp c.out seeds reach reports
  reports := reports'
  let clusters := clusterResidualGoals reports

  let findings := auditFindings reports sens clusters
  let waiting := (skipped.toArray.map toString).qsort (· < ·)
  let census := Json.mkObj [
    ("findings", toJson findings),
    ("reached", toJson reach.size),
    ("skipped", toJson waiting),
    (legacyWaitKey, toJson waiting),
    ("sensitivity", toJson sens),
    ("clusters", toJson (clusters.map fun c => (toJson c).setObjVal! legacyWaitKey (toJson c.waiting))),
    ("modules", toJson reports)
  ]
  IO.FS.writeFile (c.out / "census.json") census.compress

  if let some path := c.auditJson then
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path (Json.mkObj [("findings", toJson findings)]).compress

  let cnt (s : Status) := reports.foldl (· + ·.count s) 0
  let summary := s!"reached {reach.size} modules ({reports.size} elaborated, {skipped.size} skipped, " ++
    s!"{(reports.filter (·.headerError.isSome)).size} header errors); commands: " ++
    s!"closed {cnt .closed}, broken {cnt .broken}, repaired {cnt .repaired}, retyped {cnt .retyped}, " ++
    s!"rewritten {cnt .rewritten}, residual {cnt .residual}"
  IO.println s!"transport: {summary}"
  if c.sensitivity then
    IO.println (s!"transport sensitivity: ΔC={sens.delta.total}; refuted {sens.refutedCount}, " ++
      s!"typeSurvivor {sens.typeSurvivorCount}, proofSurvivor {sens.proofSurvivorCount}, " ++
      s!"collateral {sens.collateralCount}, orthogonal {sens.orthogonalCount}")
  if !clusters.isEmpty then
    let failed := (clusters.filter (·.bridge_verdict == .falsified)).size
    IO.println (s!"transport clusters: {clusters.size} distinct unsolved goal shape(s), {failed} falsified " ++
      s!"(top cluster blocks {clusters[0]!.count}: {clusters[0]!.signature})")

  let title := if c.sensitivity then "# transport sensitivity census" else "# transport census"
  let mut md := s!"{title}\n\n{falsifiedToMarkdown clusters}{summary}\n\n"
  if c.sensitivity || sens.delta.total > 0 then
    md := md ++ sens.toMarkdown
  if !clusters.isEmpty then
    md := md ++ clustersToMarkdown clusters

  for r in reports do
    let touched := r.records.filter fun rec =>
      rec.touched || !rec.ratchetRejections.isEmpty ||
      (c.sensitivity && (rec.sensitivity == some "typeSurvivor" || rec.sensitivity == some "proofSurvivor"))
    if touched.isEmpty && r.headerError.isNone then continue
    md := md ++ s!"## {r.module}  ({r.file})\n\n"
    if let some h := r.headerError then md := md ++ s!"header error: {h}\n\n"
    for x in touched do
      let sensTag := match x.sensitivity with | some s => s!" [{s}]" | none => ""
      md := md ++ s!"- **{x.status.label}**{sensTag} `{x.name}` ({x.kind}) l.{x.line}-{x.endLine}\n"
      for e in x.edits do
        md := md ++ s!"  - {e.strategy}: `{e.old.take 300}` -> `{e.new.take 300}`\n"
      for rej in x.ratchetRejections do
        md := md ++ s!"  - ratchet-rejected: {rej}\n"
      if x.status == .residual || x.status == .broken then
        for d in x.errors do
          md := md ++ s!"  - l.{d.line}:{d.col}\n\n```\n{(d.text.take 1500).copy}\n```\n"
    md := md ++ "\n"
  IO.FS.writeFile (c.out / "census.md") md

  if reports.size != reach.size || reports.any (fun r => r.headerError.isSome || !r.oleanWritten) then
    IO.eprintln "transport: incomplete elaboration, refusing to apply edits"
    return 1

  if c.apply && !c.sensitivity then
    for r in reports do
      if r.patched then
        let rel := (r.file.drop (root.toString.length + 1)).copy
        let src := c.out / "patched" / rel
        IO.FS.writeFile r.file (← IO.FS.readFile src)
        IO.println s!"transport: applied {rel}"

  if c.sensitivity then
    if c.failOnSurvivors && (sens.typeSurvivorCount + sens.proofSurvivorCount > 0) then return 1
    return 0
  return if cnt .residual + cnt .broken == 0 then 0 else 1

end Transport
