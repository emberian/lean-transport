import Transport.Driver
open Lean Transport

def usage : String := "transport run --root DIR (--changed F)... [--since REF] [--out DIR] [-j N] [--apply] [WORKER-FLAGS]
transport worker MOD FILE OLEAN REPORT PATCHED [WORKER-FLAGS]
worker flags: --no-repair | --lemma NAME | --rename OLD=NEW | --rewrite 'PAT ==> TMPL' (?v holes) | --tactic TAC | -D opt=val"

def setOpt (o : Options) (kv : String) : Options :=
  match kv.splitOn "=" with
  | [k, v] =>
    let n := k.toName
    if v == "true" then o.insert n (.ofBool true) else if v == "false" then o.insert n (.ofBool false)
    else match v.toNat? with
      | some k => o.insert n (.ofNat k)
      | none => o.insert n (.ofString v)
  | _ => o

partial def parseWorker (c : Cfg) : List String → Cfg
  | "--no-repair" :: r => parseWorker { c with repair := false } r
  | "--lemma" :: l :: r => parseWorker { c with lemmas := c.lemmas.push l } r
  | "--tactic" :: t :: r => parseWorker { c with tactics := c.tactics.push t } r
  | "--rename" :: kv :: r =>
    match kv.splitOn "=" with
    | [a, b] => parseWorker { c with renames := c.renames.push (a, b) } r
    | _ => parseWorker c r
  | "--rewrite" :: rw :: r =>
    match rw.splitOn "==>" with
    | [a, b] => parseWorker { c with rewrites := c.rewrites.push (a.trimAscii.copy, b.trimAscii.copy) } r
    | _ => parseWorker c r
  | "-D" :: kv :: r => parseWorker { c with opts := setOpt c.opts kv } r
  | _ :: r => parseWorker c r
  | [] => c

def workerFlagArity : String → Nat
  | "--no-repair" => 0 | "--rewrite" | "--lemma" | "--tactic" | "--rename" | "-D" => 1 | _ => 0

def gitChanged (root : System.FilePath) (ref : String) : IO (Array System.FilePath) := do
  let top := (← IO.Process.run { cmd := "git", args := #["-C", root.toString, "rev-parse", "--show-toplevel"] }).trimAscii.copy
  let d ← IO.Process.run { cmd := "git", args := #["-C", root.toString, "diff", "--name-only", ref, "--", "*.lean"] }
  let u ← IO.Process.run { cmd := "git", args := #["-C", root.toString, "ls-files", "--others", "--exclude-standard", "--", "*.lean"] }
  let ds : List System.FilePath := ((d.splitOn "\n").filter (· != "")).map (fun (s : String) => (top : System.FilePath) / s)
  let us : List System.FilePath := ((u.splitOn "\n").filter (· != "")).map (fun (s : String) => root / s)
  return (ds ++ us).toArray

partial def parseRun (c : Transport.DCfg) (since : Option String) : List String → Transport.DCfg × Option String
  | "--root" :: d :: r => parseRun { c with root := d } since r
  | "--out" :: d :: r => parseRun { c with out := d } since r
  | "--changed" :: f :: r => parseRun { c with changed := c.changed.push f } since r
  | "--since" :: s :: r => parseRun c (some s) r
  | "-j" :: n :: r => parseRun { c with jobs := n.toNat?.getD 8 } since r
  | "--apply" :: r => parseRun { c with apply := true } since r
  | f :: r =>
    if workerFlagArity f == 1 then
      match r with
      | v :: r' => parseRun { c with workerArgs := c.workerArgs ++ #[f, v] } since r'
      | [] => (c, since)
    else parseRun { c with workerArgs := c.workerArgs.push f } since r
  | [] => (c, since)

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "worker" :: mod :: file :: olean :: report :: patched :: flags =>
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let cfg := parseWorker {} flags
    let rep ← runModule cfg mod.toName file olean patched
    IO.FS.createDirAll ((report : System.FilePath).parent.getD ".")
    IO.FS.writeFile report (toJson rep).compress
    let bad := rep.count .residual + rep.count .broken
    IO.eprintln s!"  {mod}: closed {rep.count .closed}, repaired {rep.count .repaired}, retyped {rep.count .retyped}, rewritten {rep.count .rewritten}, residual {rep.count .residual}, broken {rep.count .broken} ({rep.seconds}s)"
    return if rep.headerError.isSome then 2 else if bad == 0 then 0 else 0
  | "run" :: rest =>
    let (c, since) := parseRun { root := ".", out := "transport-out", changed := #[] } none rest
    let c ← match since with
      | some ref => pure { c with changed := c.changed ++ (← gitChanged c.root ref) }
      | none => pure c
    runDriver c
  | _ => IO.println usage; return 1
