import Transport.Driver
open Lean Transport

def usage : String := "transport run --root DIR (--changed F)... [--since REF] [--out DIR] [--audit-json FILE] [-j N] [--apply] [WORKER-FLAGS]
transport sensitivity --root DIR (--changed F)... [--since REF] [--out DIR] [--audit-json FILE] [-j N] [--fail-on-survivors]
transport worker MOD FILE OLEAN REPORT PATCHED [WORKER-FLAGS]
worker flags:
  --no-repair
  --iso OLD,NEW,EMBED,PROJ,LAW
  --rel [R_MOD:]R_NAME --lemma SOURCE
  --lemma NAME
  --rename OLD=NEW
  --rewrite 'PAT ==> TMPL' (?v holes)
  --tactic TAC
  --strict-statements | --allow-type-change
  -D opt=val"

def setOpt (o : Options) (kv : String) : Options :=
  match kv.splitOn "=" with
  | [k, v] =>
    let n := k.toName
    if v == "true" then o.insert n (.ofBool true) else if v == "false" then o.insert n (.ofBool false)
    else match v.toNat? with
      | some k => o.insert n (.ofNat k)
      | none => o.insert n (.ofString v)
  | _ => o

partial def parseWorker (c : Cfg) : List String → Except String Cfg
  | "--no-repair" :: r => parseWorker { c with repair := false } r
  | "--strict-statements" :: r => parseWorker { c with strictStatements := true, allowTypeChange := false } r
  | "--allow-type-change" :: r => parseWorker { c with allowTypeChange := true } r
  | "--iso" :: spec :: r =>
    match (spec.splitOn ",").map (fun s => s.trimAscii.copy) with
    | [oldT, newT, emb, prj, law] =>
      if [oldT, newT, emb, prj, law].any String.isEmpty then .error "empty field in --iso"
      else
        let iso : IsoSpec := { oldType := oldT, newType := newT, embed := emb, proj := prj, law }
        parseWorker { c with isos := c.isos.push iso } r
    | _ => .error "expected --iso OLD,NEW,EMBED,PROJ,LAW"
  | "--rel" :: spec :: r =>
    match (spec.splitOn ":").map (·.trimAscii.copy) with
    | [nm] => parseWorker { c with rels := c.rels.push ⟨"", nm⟩ } r
    | [m, nm] => parseWorker { c with rels := c.rels.push ⟨m, nm⟩ } r
    | _ => .error "expected --rel [MODULE:]RELATION"
  | "--lemma" :: l :: r => parseWorker { c with lemmas := c.lemmas.push l } r
  | "--tactic" :: t :: r => parseWorker { c with tactics := c.tactics.push t } r
  | "--rename" :: kv :: r =>
    match kv.splitOn "=" with
    | [a, b] => parseWorker { c with renames := c.renames.push (a, b) } r
    | _ => .error "expected --rename OLD=NEW"
  | "--rewrite" :: rw :: r =>
    match rw.splitOn "==>" with
    | [a, b] => parseWorker { c with rewrites := c.rewrites.push (a.trimAscii.copy, b.trimAscii.copy) } r
    | _ => .error "expected --rewrite PATTERN ==> TEMPLATE"
  | "-D" :: kv :: r => parseWorker { c with opts := setOpt c.opts kv } r
  | f :: _ => .error s!"unknown flag or missing value: {f}"
  | [] =>
    if c.renames.any (·.1.isEmpty) then .error "empty --rename source"
    else if c.rels.any (·.relName.isEmpty) then .error "empty --rel relation"
    else if c.repair && !c.rels.isEmpty && c.lemmas.isEmpty then
      .error "--rel requires --lemma SOURCE for transfer"
    else .ok c

def workerFlagArity : String → Nat
  | "--no-repair" | "--strict-statements" | "--allow-type-change" => 0
  | "--iso" | "--rel" | "--rewrite" | "--lemma" | "--tactic" | "--rename" | "-D" => 1
  | _ => 0

def gitChanged (root : System.FilePath) (ref : String) : IO (Array System.FilePath) := do
  let root ← IO.FS.realPath root
  let top := (← IO.Process.run { cmd := "git", args := #["-C", root.toString, "rev-parse", "--show-toplevel"] }).trimAscii.copy
  let d ← IO.Process.run { cmd := "git", args := #["-C", root.toString, "diff", "--name-only", ref, "--", "*.lean"] }
  let u ← IO.Process.run { cmd := "git", args := #["-C", root.toString, "ls-files", "--others", "--exclude-standard", "--", "*.lean"] }
  let ds : List System.FilePath := ((d.splitOn "\n").filter (· != "")).map (fun (s : String) => (top : System.FilePath) / s)
  let us : List System.FilePath := ((u.splitOn "\n").filter (· != "")).map (fun (s : String) => root / s)
  return (ds ++ us).toArray

partial def parseRun (c : Transport.DCfg) (since : Option String) : List String → Transport.DCfg × Option String
  | "--root" :: d :: r => parseRun { c with root := d } since r
  | "--out" :: d :: r => parseRun { c with out := d } since r
  | "--audit-json" :: p :: r => parseRun { c with auditJson := some p } since r
  | "--rel" :: spec :: r => parseRun { c with relations := c.relations.push spec } since r
  | "--changed" :: f :: r => parseRun { c with changed := c.changed.push f } since r
  | "--since" :: s :: r => parseRun c (some s) r
  | "-j" :: n :: r => parseRun { c with jobs := n.toNat?.getD 0 } since r
  | "--apply" :: r => parseRun { c with apply := true } since r
  | "--fail-on-survivors" :: r => parseRun { c with failOnSurvivors := true } since r
  | f :: r =>
    if workerFlagArity f == 1 then
      match r with
      | v :: r' => parseRun { c with workerArgs := c.workerArgs ++ #[f, v] } since r'
      | [] => ({ c with workerArgs := c.workerArgs.push f }, since)
    else parseRun { c with workerArgs := c.workerArgs.push f } since r
  | [] => (c, since)

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "worker" :: mod :: file :: olean :: report :: patched :: flags =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let cfg ← match parseWorker {} flags with
      | .ok cfg => pure cfg
      | .error err => throw <| IO.userError s!"transport: {err}"
    let rep ← runModule cfg mod.toName file olean patched
    IO.FS.createDirAll ((report : System.FilePath).parent.getD ".")
    IO.FS.writeFile report (toJson rep).compress
    IO.eprintln s!"  {mod}: closed {rep.count .closed}, repaired {rep.count .repaired}, retyped {rep.count .retyped}, rewritten {rep.count .rewritten}, residual {rep.count .residual}, broken {rep.count .broken} ({rep.seconds}s)"
    -- A usable recovery olean lets the driver continue the census downstream.
    if let some msg := rep.headerError then IO.eprintln msg
    return if rep.oleanWritten then 0 else 2
  | cmd :: rest =>
    unless cmd == "run" || cmd == "sensitivity" do
      IO.println usage
      return 1
    initSearchPath (← findSysroot)
    let (c, since) := parseRun {
      root := ".", out := "transport-out", changed := #[], sensitivity := cmd == "sensitivity"
    } none rest
    let args := c.workerArgs ++ c.relations.flatMap (fun r => #["--rel", r])
    if let .error err := parseWorker {} args.toList then
      IO.eprintln s!"transport: {err}"
      return 2
    let c ← match since with
      | some ref => pure { c with changed := c.changed ++ (← gitChanged c.root ref) }
      | none => pure c
    runDriver c
  | _ => IO.println usage; return 1
