import Lean
import Transport.BridgeFalsify

/-! The census: what happened to every command of every module the change reaches. -/

namespace Transport
open Lean

/-- One diagnostic, located. -/
structure Diag where
  line : Nat
  col : Nat
  text : String
  deriving ToJson, FromJson, Inhabited

/-- What became of one command after the change.
* `closed`   re-elaborated against the changed upstream with no error and no edit;
* `broken`   errored, and repair was off (the "before" census);
* `repaired` a proof was replaced; the statement is untouched;
* `retyped`  a concrete-data pin (`#guard a == lit`, `theorem t : a = lit`, a `#guard_msgs`
             docstring) had its literal side re-typed to the value the changed definitions compute:
             the STATEMENT changed, which is the point of a pin, and the census prints old -> new;
* `rewritten` the change's own renames / term rewrites (`--rename`, `--rewrite`) were enough;
* `residual` errored and no strategy closed it: a named goal left for a person. -/
inductive Status where
  | closed | broken | repaired | retyped | rewritten | residual
  deriving ToJson, FromJson, BEq, Inhabited, Repr

def Status.label : Status → String
  | .closed => "closed" | .broken => "broken" | .repaired => "repaired"
  | .retyped => "retyped" | .rewritten => "rewritten" | .residual => "residual"

/-- Representation-isomorphism triple (`--iso OLD,NEW,EMBED,PROJ,LAW`), where
`embed : Old → New`, `proj : New → Old`, and `law : ∀ x, proj (embed x) = x`. -/
structure IsoSpec where
  oldType : String
  newType : String
  embed : String
  proj : String
  law : String
  deriving ToJson, FromJson, BEq, Inhabited, Repr

/-- All module artifact paths associated with an `.olean` path `p`:
`.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`, and `.ilean`. -/
def companionPaths (p : System.FilePath) : Array System.FilePath :=
  #[p, p.addExtension "server", p.addExtension "private",
    p.withExtension "ir", p.withExtension "ir.sig", p.withExtension "ilean"]

/-- Never write through a stale companion symlink if unlinking it fails. -/
def removeIfPresent (p : System.FilePath) : IO Unit := do
  try IO.FS.removeFile p catch e =>
    unless e matches .noFileOrDirectory .. do throw e

structure Edit where
  strategy : String
  trustTier : String := "tactic"
  old : String
  new : String
  deriving ToJson, FromJson, Inhabited

/-- Evidence from a failed relational proof attempt, before trying the next candidate. -/
structure TransferFailure where
  tactic : String
  detail : String
  missingBridges : Array String := #[]
  deriving ToJson, FromJson, Inhabited

/-- Wire format shared with LeanAudit.Finding. -/
structure Finding where
  severity : String
  rule : String
  decl : String
  detail : String
  deriving ToJson, FromJson, Inhabited, BEq

/-- A worker retains the correspondence between a displayed target and the
closed proposition checked in its original elaboration environment. -/
structure BridgeGoal where
  rawGoal : String
  locals : Array String := #[]
  closedType : Option String := none
  screen : BridgeFalsify.Result := {}
  source : String
  deriving ToJson, FromJson, Inhabited

/-- Common fields on clusters and individual waiting declarations. -/
structure BridgeEvidence where
  bridge_verdict : BridgeFalsify.Verdict := .non_executable
  counterexample : Option String := none
  refutation_checked : Bool := false
  tested_witnesses : Nat := 0
  closed_bridge_stmt : Option String := none
  screen_reason : Option String := none
  deriving ToJson, FromJson, Inhabited

structure Record where
  name : String
  kind : String
  line : Nat
  endLine : Nat
  status : Status
  /-- Only a successful relational transfer earns "certified". -/
  trustTier : String := "none"
  errors : Array Diag := #[]
  edits : Array Edit := #[]
  goals : Array String := #[]
  bridgeGoals : Array BridgeGoal := #[]
  transferFailures : Array TransferFailure := #[]
  ratchetFindings : Array Finding := #[]
  ratchetRejections : Array String := #[]
  inTypeCone : Bool := false
  inProofCone : Bool := false
  positiveTriggers : Array String := #[]
  negativeTriggers : Array String := #[]
  sensitivity : Option String := none
  deriving ToJson, FromJson, Inhabited

structure ModuleReport where
  module : String
  file : String
  headerError : Option String := none
  oleanWritten : Bool := false
  patched : Bool := false
  seconds : Float := 0
  records : Array Record := #[]
  deriving ToJson, FromJson, Inhabited

def ModuleReport.count (r : ModuleReport) (s : Status) : Nat :=
  r.records.foldl (fun n x => if x.status == s then n + 1 else n) 0

/-- A command that is neither `closed` nor merely syntactic noise is "touched". -/
def Record.touched (r : Record) : Bool := r.status != .closed

end Transport
