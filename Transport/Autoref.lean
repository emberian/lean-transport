module
public import Transport.MonadRel
public meta import Lean

/-! ## Schematic refinement

`#autoref fast from spec via R` compiles a new definition and registers
`spec_fast_rel : R spec fast`. A base relation may also be supplied for the
arguments or state of a computation. Extend the search with `@[autoref_rule 200]`
and the existing `@[parametric]` database.
-/
namespace Transport.Parametricity
public meta section
open Lean Meta Elab Command Refinement

namespace Autoref

/-- Phase 1. Expand only the source definition and explicitly marked helpers.
The solver dispatches on the tagged operation again under every binder. -/
private def normalize (src : Expr) : MetaM Expr := do
  let some body ← unfoldDefinition? src | throwError "expected an unfoldable definition"
  transform body (pre := fun e => do
    let op ← tag e
    if op.term != e then return .visit op.term
    return .continue)

/-- Phase 2. A supplied relation on the entire input has precedence. Otherwise
lift a base relation through arrows and state, keeping other carriers fixed. -/
private partial def inferTarget (ty : Expr) (base : Option Expr) : MetaM Expr := do
  if let some r := base then
    let some (a,_) ← endpoints? r | throwError "expected a binary relation, got {r}"
    if ← isDefEq a ty then return r
  if ty.isForall && !ty.bindingBody!.hasLooseBVars then
    let d ← inferTarget ty.bindingDomain! base
    let c ← inferTarget ty.bindingBody! base
    return ← mkAppM ``Rel.arr #[d,c]
  if ty.isAppOfArity ``StateM 2 ||
      (ty.isAppOfArity ``StateT 3 && ty.getAppArgs[1]!.isConstOf ``Id) then
    let s ← inferTarget ty.getAppArgs[0]! base
    let r ← inferTarget ty.appArg! base
    let u := ty.getAppFn.constLevels!.head!
    let id := mkConst ``IdRel [u]
    let m := mkConst ``Id [u]
    let some (a,b) ← endpoints? r | throwError "bad result relation"
    let some (x,y) ← endpoints? s | throwError "bad state relation"
    return ← mkAppOptM ``StateTRel #[m,m,a,b,x,y,s,id,r]
  mkAppOptM ``Eq #[ty]

/-- Phase 4. Use a small simp set so cleanup does not expand the new program
into its specification. Definitional eta reduction needs no equality cast. -/
private def optimize (r src body proof : Expr) : MetaM (Expr × Expr) := do
  let mut thms : SimpTheorems := {}
  for n in [``List.map_id, ``Array.map_id, ``pure_bind, ``List.toList_toArray, ``Array.toArray_toList] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (out, _) ← simp body ctx
  let proof ← if let some eq := out.proof? then
      mkEqMP (← mkCongrArg (mkApp r src) eq) proof
    else pure proof
  let value ← transform out.expr (post := fun e => return .done e.eta)
  return (value, proof)

/-- Reject residual calls to the specification and occurrences of erased
carriers in executable terms, including implicit type arguments. -/
private partial def checkCarrier (body r : Expr) : MetaM Unit := do
  if r.isAppOfArity ``Rel.arr 6 then
    checkCarrier body r.getAppArgs[4]!
    checkCarrier body r.getAppArgs[5]!
    return
  let some (a,b) ← endpoints? r | return
  if ← isDefEq a b then return
  -- Check intermediate values too. A call to a projection such as
  -- Array.toList may have no explicit List parameter in the syntax.
  forEachExpr body fun e => do
    if e == a || (← inferType e) == a then
      throwError "generated code still mentions the abstract carrier {a} at {e}"

private def generate (src : Expr) (base : Option Expr) : TermElabM (Expr × Expr × Expr) := do
  let body ← normalize src
  let r ← inferTarget (← inferType src) base
  if let some supplied := base then
    let supplied ← instantiateMVars supplied
    unless ((← instantiateMVars r).find? (· == supplied)).isSome do
      throwError "the supplied relation {supplied} does not match the source type {← inferType src}"
  let some (dom,cod) ← endpoints? r | throwError "malformed relation {r}"
  unless ← isDefEq dom (← inferType src) do throwError "source type mismatch"
  -- Phase 3. Solve for both a program and a proof. No open proof goals
  -- or residual instance holes are allowed across this boundary.
  let targetTy ← mkFreshTypeMVar
  unless ← isDefEq targetTy cod do throwError "cannot infer the target type"
  let rhs ← mkFreshExprMVar targetTy
  let hints := hintsOf r
  let proof ← solve { hints, generate := true } (mkApp2 r body rhs)
  let r ← instantiateMVars r
  let (value, pr) ← optimize r src (← instantiateMVars rhs) (← instantiateMVars proof)
  let value ← instantiateMVars value
  let pr ← instantiateMVars pr
  if value.hasMVar || pr.hasMVar || r.hasMVar || pr.hasSorry || value.hasSorry then
    throwError "incomplete refinement of {src}"
  check value
  check pr
  unless ← isDefEq (← inferType pr) (mkApp2 r src value) do throwError "invalid refinement proof"
  if value.getUsedConstants.contains src.constName! then throwError "residual call to {src}"
  checkCarrier value r
  -- Check dependencies of imported rules as well as the proof syntax.
  for n in pr.getUsedConstants ++ value.getUsedConstants do
    let axs ← collectAxioms n
    if axs.contains ``sorryAx || axs.contains ``Classical.choice then
      throwError "refinement of {src} depends on {n} with axioms {axs}"
  return (r, value, pr)

syntax (name := autorefCmd) "#autoref " ident " from " ident (" via " term)? : command

@[command_elab autorefCmd]
def elabAutoref : CommandElab
  | `(#autoref $dst:ident from $spec:ident $[via $rel]?) => liftTermElabM do
    let srcName ← realizeGlobalConstNoOverloadWithInfo spec
    let ci ← getConstInfo srcName
    let src := mkConst srcName (ci.levelParams.map mkLevelParam)
    let base ← rel.mapM fun stx => do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let (r, value, pr) ← generate src base
    let name := (← getCurrNamespace) ++ dst.getId
    let thm := name.getPrefix ++ Name.mkSimple s!"{srcName.getString!}_{name.getString!}_rel"
    let levelParams := ci.levelParams
    let ty ← instantiateMVars (← inferType value)
    addAndCompile (.defnDecl {
      name, levelParams, type := ty, value
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
    let type := mkApp2 r src (mkConst name (levelParams.map mkLevelParam))
    addDecl (.thmDecl { name := thm, levelParams, type, value := pr })
    parametricExt.add { declName := thm, absHead? := some srcName, concHead? := some name } .global
    logInfo m!"generated {name} : {ty}\n{thm} : {type}"
  | _ => throwUnsupportedSyntax

end Autoref
end
end Transport.Parametricity
