import Lean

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

structure Edit where
  strategy : String
  old : String
  new : String
  deriving ToJson, FromJson, Inhabited

structure Record where
  name : String
  kind : String
  line : Nat
  endLine : Nat
  status : Status
  errors : Array Diag := #[]
  edits : Array Edit := #[]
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
