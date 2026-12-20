module
public import Transport.EUnif.Hint
public meta import Lean

/-!
# Proof-producing equational unification

The interface always returns homogeneous equality (including on propositions). This
lets all consumers use the same congruence and transport operations. Each speculative
step is transactional. Depth counts nested calls, while the higher-order branch budget
is shared across failed attempts.
-/

namespace Transport
open Parametricity

public section
namespace EUnif

-- These also work when one summand is schematic. Arithmetic dischargers
-- deliberately refuse to run with unresolved operands.
@[eunif_hint] theorem nat_add (a b : Nat) : a + b = b + a := Nat.add_comm a b
@[eunif_hint] theorem int_add (a b : Int) : a + b = b + a := Int.add_comm a b
@[eunif_hint] theorem bv_add {w} (a b : BitVec w) : a + b = b + a := BitVec.add_comm a b

@[eunif_hint] theorem comp_eq {A : Sort _} {B : Sort _} (R : Rel A B) : Rel.comp R Eq = R := by
  funext a b
  exact propext ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨b, h, rfl⟩⟩

@[eunif_hint] theorem eq_comp {A : Sort _} {B : Sort _} (R : Rel A B) : Rel.comp Eq R = R := by
  funext a b
  exact propext ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨a, rfl, h⟩⟩

attribute [eunif_hint] Parametricity.Rel.inv_inv

@[eunif_hint] theorem list_eq {A : Type _} : ListRel (@Eq A) = Eq := by
  funext xs ys
  apply propext
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => rw [h, ih]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih

@[eunif_hint] theorem option_eq {A : Type _} : OptionRel (@Eq A) = Eq := by
  funext x y
  apply propext
  constructor
  · intro h
    cases h with
    | none => rfl
    | some h => rw [h]
  · rintro rfl
    cases x
    · exact .none
    · exact .some rfl

@[eunif_hint] theorem prod_eq {A : Type _} {B : Type _} : ProdRel (@Eq A) (@Eq B) = Eq := by
  funext x y
  exact propext ⟨fun h => Prod.ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

@[eunif_hint] theorem array_eq {A : Type _} : ArrayRel (@Eq A) = Eq := by
  funext x y
  simp [ArrayRel, list_eq]

@[eunif_hint] theorem arr_eq {A : Sort _} {B : Sort _} : Rel.arr (@Eq A) (@Eq B) = Eq := by
  funext f g
  exact propext ⟨fun h => funext fun x => h x x rfl, by rintro rfl _ _ rfl; rfl⟩

-- As with Lean's grind marker, keep the evidence but delaborate it to a
-- replayable tactic instead of the reflected arithmetic certificate.
theorem omegaProof {p : Prop} (h : p) : p := h

@[app_unexpander omegaProof]
meta def unexpandOmega : Lean.PrettyPrinter.Unexpander := fun _ => `(by omega)

end EUnif
end

public meta section
open Lean Meta Elab Tactic

structure EUnifCfg where
  maxDepth : Nat := 24
  maxHintDepth : Nat := 4
  maxHouDepth : Nat := 4
  maxBranches : Nat := 16
  simp : Bool := true
  arith : Bool := true
  deriving Inhabited

/-- Simplify only the supplied term. Return the normal form and an equality to it. -/
def simpsTo (s : Expr) : MetaM (Expr × Expr) := do
  let ctx ← Simp.mkContext (config := { maxSteps := 2048 })
    (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Meta.simp s ctx #[← Simp.getSimprocs]
  return (r.expr, ← r.getProof' s)

namespace EUnif

private abbrev Solver := Expr → Expr → MetaM (Option Expr)

private def defeq (a b : Expr) : MetaM Bool :=
  commitWhen <| withReducibleAndInstances (isDefEq a b)

private def refl? (a b : Expr) : MetaM (Option Expr) := do
  if ← defeq a b then return some (← mkEqRefl a)
  return none

/-- Ignore βη, annotations and all differences between schematic names.
The dummy expression is only compared structurally, never used to construct a proof. -/
def progressKey (s : Expr) : MetaM Expr := do
  let clean ← Core.transform (← instantiateMVars s) (pre := fun e =>
    return if e.isMData then .visit e.consumeMData else .continue)
  let s ← Sym.etaReduceAll (← Core.betaReduce clean)
  return s.replace fun e => if e.isMVar then some (.mvar ⟨.anonymous⟩) else none

private def solvePremise (solve : Solver) (ty : Expr) : MetaM (Option Expr) := do
  for h in ← getLocalHyps do
    if ← defeq (← inferType h) ty then return some h
  if let some (_, lhs, rhs) := ty.eq? then return ← solve lhs rhs
  if ty.isAppOfArity ``Iff 2 then
    let some h ← solve ty.appFn!.appArg! ty.appArg! | return none
    return some (← mkAppM ``Iff.of_eq #[h])
  if ty.isForall then
    return ← forallTelescope ty fun xs body => do
      let some (_, a, b) := body.eq? | return none
      let some h ← solve a b | return none
      return some (← mkLambdaFVars xs h)
  return none

private def useHint (hint : Hint) (solve : Solver) (lhs rhs : Expr) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    let c ← mkConstWithFreshMVarLevels hint.name
    let (xs, bis, t) ← forallMetaTelescope (← inferType c)
    unless ← defeq t.appFn!.appArg! lhs do return none
    let some tail ← solve t.appArg! rhs | return none
    for x in xs, bi in bis do
      if ← x.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType x)
      if bi.isInstImplicit then
        let some inst ← synthInstance? ty | return none
        x.mvarId!.assign inst
      else if ← isProp ty then
        let some p ← solvePremise solve ty | return none
        x.mvarId!.assign p
    unless ← xs.allM (·.mvarId!.isAssigned) do return none
    let h ← instantiateMVars (mkAppN c xs)
    let h ← if t.isAppOf ``Iff then mkAppM ``propext #[h] else pure h
    return some (← mkEqTrans h tail)

private def quick (solve : Solver) (depth : Nat) (lhs rhs : Expr) : MetaM (Option Expr) := do
  if let some h ← refl? lhs rhs then return some h
  let tree := hintExt.getState (← getEnv)
  for (a, b, flip) in #[(lhs, rhs, false), (rhs, lhs, true)] do
    for hint in ← withReducibleAndInstances (tree.getUnify a) do
      if hint.recursive && depth == 0 then continue
      let next := if hint.recursive then solve else refl?
      if let some h ← useHint hint next a b then
        return some (← if flip then mkEqSymm h else pure h)
  return none

private def simplify (solve : Solver) (s t : Expr) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    let (s', h) ← simpsTo s
    if (← progressKey s) == (← progressKey s') then return none
    if let some ht ← solve s' t then return some (← mkEqTrans h ht)
    let (t', ht) ← simpsTo t
    if (← progressKey t) == (← progressKey t') then return none
    let some mid ← solve s' t' | return none
    return some (← mkEqTrans h (← mkEqTrans mid (← mkEqSymm ht)))

/-- The budget is in Lean's user-facing heartbeat units, shared by both dischargers.
Respect an enclosing command's smaller remaining budget. -/
private def arithmetic (lhs rhs : Expr) : MetaM (Option Expr) := commitWhenSomeNoEx? do
  if lhs.hasMVar || rhs.hasMVar then return none
  let ty ← inferType lhs
  let some n := ty.getAppFn.constName? | return none
  unless #[``Nat, ``Int, ``Fin, ``BitVec, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains n do
    return none
  unless ← defeq ty (← inferType rhs) do return none
  let cap := 24000 * 1000
  let remaining ← getRemainingHeartbeats
  let budget := if (← getMaxHeartbeats) == 0 then cap else min cap remaining
  if budget == 0 then return none
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := budget }) do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
    let g := goal.mvarId!
    let ok ← observing? do
      if let some sub ← g.falseOrByContra then
        sub.withContext do Omega.omega (← getLocalHyps).toList sub
    if ok.isNone then
      unless (← LibrarySearch.grindDischarger g).isSome do return none
    Core.checkSystem "Transport.EUnif"
    let h ← instantiateMVars goal
    if h.hasExprMVar || h.hasSorry then return none
    if ok.isSome then return some (← mkAppM ``omegaProof #[h])
    return some h

private def congruence (solve : Solver) (lhs rhs : Expr) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    if lhs.isLambda && rhs.isLambda then
      unless ← defeq lhs.bindingDomain! rhs.bindingDomain! do return none
      return ← withLocalDeclD lhs.bindingName! lhs.bindingDomain! fun x => do
        let some h ← solve (lhs.bindingBody!.instantiate1 x) (rhs.bindingBody!.instantiate1 x)
          | return none
        return some (← mkAppM ``funext #[← mkLambdaFVars #[x] h])
    let argsL := lhs.getAppArgs
    let argsR := rhs.getAppArgs
    unless lhs.isApp && rhs.isApp do return none
    let head? ← if argsL.size == argsR.size then refl? lhs.getAppFn rhs.getAppFn else pure none
    let some head := head? | do
      -- A hint may relate partially applied operators, e.g. (R.comp Eq) and R
      -- inside (R.comp Eq) x y. Peel their common suffix before looking it up.
      unless ← defeq (← inferType lhs.appFn!) (← inferType rhs.appFn!) do return none
      discard <| defeq lhs.appArg! rhs.appArg!
      let some f ← solve lhs.appFn! rhs.appFn! | return none
      let some arg ← solve lhs.appArg! rhs.appArg! | return none
      return some (← mkCongr f arg)
    -- Later arguments may determine parameters of earlier mismatches.
    for a in argsL, b in argsR do discard <| defeq a b
    let mut h := head
    for a in argsL, b in argsR do
      if ← defeq a b then
        h ← mkCongrFun h a
      else
        let some ha ← solve a b | return none
        h ← mkCongr h ha
    return some h

/-- Generate one candidate at a time. Fresh functions are created in the context of F
so they can only use the temporary telescope through their explicit arguments. -/
private def candidate (f : MVarId) (arity index : Nat) (rigid : Expr) :
    MetaM (Expr × Array Expr) := do
  let decl ← f.getDecl
  forallBoundedTelescope decl.type arity fun zs _ => do
    unless zs.size == arity do failure
    if index < arity then return (← mkLambdaFVars zs zs[index]!, #[])
    let mut body := rigid.getAppFn
    let mut holes := #[]
    for arg in rigid.getAppArgs do
      let ty ← whnf (← inferType body)
      unless ty.isForall do failure
      -- Preserve the rigid operator's type and instance parameters.
      if !ty.binderInfo.isExplicit then
        body := mkApp body arg
      else
        let hTy ← mkForallFVars zs ty.bindingDomain!
        let h ← mkFreshExprMVarAt decl.lctx decl.localInstances hTy
        body := mkApp body (mkAppN h zs)
        holes := holes.push h
    return (← mkLambdaFVars zs body, holes)

private def higherOrder (solve : Solver) (fuel : IO.Ref Nat) (flex rigid : Expr) :
    MetaM (Option Expr) := do
  let .mvar f := flex.getAppFn | return none
  if !flex.isApp || rigid.getAppFn.isMVar || rigid.containsMVar f then return none
  let arity := flex.getAppNumArgs
  for i in [:arity+1] do
    if (← fuel.get) == 0 then break
    fuel.modify (· - 1)
    let attempt ← commitWhenSomeNoEx? do
      let (value, holes) ← candidate f arity i rigid
      unless ← defeq (mkMVar f) value do return none
      let some p ← solve (value.beta flex.getAppArgs) rigid | return none
      unless ← holes.allM (·.mvarId!.isAssigned) do return none
      return some p
    if attempt.isSome then return attempt
  return none

private partial def go (cfg : EUnifCfg) (fuel : IO.Ref Nat) (lhs rhs : Expr) :
    MetaM (Option Expr) := commitWhenSome? do
  Core.checkSystem "Transport.EUnif"
  let lhs := (← instantiateMVars lhs).consumeMData.headBeta
  let rhs := (← instantiateMVars rhs).consumeMData.headBeta
  if cfg.maxDepth == 0 then return ← refl? lhs rhs
  let sub := { cfg with maxDepth := cfg.maxDepth - 1 }
  let fast := quick (go { sub with maxHintDepth := cfg.maxHintDepth - 1 } fuel) cfg.maxHintDepth
  if let some p ← fast lhs rhs then return some p
  if cfg.simp then
    if let some p ← simplify fast lhs rhs then return some p
    if let some p ← simplify fast rhs lhs then return some (← mkEqSymm p)
  if let some p ← congruence (go sub fuel) lhs rhs then return some p
  if cfg.arith then
    if let some p ← arithmetic lhs rhs then return some p
  if cfg.maxHouDepth > 0 then
    let hou := higherOrder (go { sub with maxHouDepth := cfg.maxHouDepth - 1 } fuel) fuel
    if let some p ← hou lhs rhs then return some p
    if let some p ← hou rhs lhs then return some (← mkEqSymm p)
  return none

end EUnif

/-- Unify modulo proved equations. Failure restores the input metavariable context. -/
def eUnify (lhs rhs : Expr) (cfg : EUnifCfg := {}) : MetaM (Option Expr) :=
  commitWhenSome? do
    unless ← isDefEq (← inferType lhs) (← inferType rhs) do return none
    let some p ← EUnif.go cfg (← IO.mkRef cfg.maxBranches) lhs rhs | return none
    let p ← instantiateMVars p
    unless ← isDefEq (← inferType p) (← mkEq lhs rhs) do return none
    return some p

/-- Directional variant. Require actual progress on the left before matching. -/
def simpsToUnif (lhs rhs : Expr) (cfg : EUnifCfg := {}) : MetaM (Option Expr) :=
  commitWhenSome? do
    let (s, p) ← simpsTo lhs
    if (← EUnif.progressKey lhs) == (← EUnif.progressKey s) then return none
    let some h ← eUnify s rhs { cfg with simp := false } | return none
    return some (← mkEqTrans p h)

def eExact (g : MVarId) (e : Expr) (cfg : EUnifCfg := {}) : MetaM Bool :=
  g.withContext <| commitWhen do
    let some p ← eUnify (← inferType e) (← g.getType) cfg | return false
    if p.isAppOf ``Eq.refl then g.assign e else g.assign (← mkEqMP p e)
    return true

def eAssumption (g : MVarId) (cfg : EUnifCfg := {}) : MetaM Bool := g.withContext do
  if ← g.assumptionCore then return true
  for h in (← getLocalHyps).reverse do
    if ← eExact g h cfg then return true
  return false

/-- Match under the same range of telescope lengths as Lean's apply. Open proof
premises precede data parameters, so proving a premise can determine an implicit. -/
def eApply (g : MVarId) (e : Expr) (cfg : EUnifCfg := {}) :
    MetaM (Option (List MVarId)) := g.withContext do
  let target ← g.getType
  let ty ← inferType e
  let (n, flex) ← getExpectedNumArgsAux ty
  let skip ← getExpectedNumArgs target
  let start := if flex then n else n - skip
  for i in [start:n+1] do
    let result ← commitWhenSomeNoEx? do
      let (xs, bis, concl) ← forallMetaTelescopeReducing ty i
      let some h ← eUnify target concl cfg | return none
      postprocessAppMVars `eapply g xs bis
      appendParentTag g xs bis
      let app := mkAppN e xs
      let pr ← if h.isAppOf ``Eq.refl then pure app else mkEqMPR h app
      let pr ← instantiateMVars pr
      let mut proofs := #[]
      let mut data := #[]
      for m in (xs.map Expr.mvarId! ++ (← getMVarsNoDelayed e)) do
        if ← m.isAssigned then continue
        m.headBetaType
        if ← isProp (← m.getType) then proofs := proofs.push m else data := data.push m
      g.assign pr
      return some (proofs ++ data).toList
    if result.isSome then return result
  return none

elab "eexact " t:term : tactic => withMainContext do
  let e ← elabTerm t none
  let g ← getMainGoal
  unless ← eExact g e do
    throwError "cannot transport {← inferType e} to {← g.getType}"
  replaceMainGoal []

elab "eassumption" : tactic => liftMetaFinishingTactic fun g => do
  unless ← eAssumption g do throwTacticEx `eassumption g

elab "eapply " t:term : tactic => withMainContext do
  let e ← elabTermForApply t
  let g ← getMainGoal
  let some goals ← eApply g e | throwTacticEx `eapply g m!"cannot match {← inferType e}"
  replaceMainGoal goals

/-- Simplify the left side of an equality, then match its right side. -/
elab &"simps_to" : tactic => liftMetaFinishingTactic fun g => g.withContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq?
    | throwTacticEx `simps_to g "expected an equality"
  let some p ← simpsToUnif lhs rhs
    | throwTacticEx `simps_to g "the left side did not simplify to a matching term"
  g.assign p

elab "have_simps_to " h:ident " : " t:term : tactic => withMainContext do
  let lhs ← elabTerm t none (mayPostpone := false)
  let (rhs, p) ← simpsTo lhs
  let (_, g) ← (← getMainGoal).note h.getId p (← mkEq lhs rhs)
  replaceMainGoal [g]

elab "#simps_to " t:term : command => Command.runTermElabM fun _ => do
  let lhs ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let lhs ← instantiateMVars lhs
  let (rhs, p) ← simpsTo lhs
  check p
  logInfo (← mkEq lhs rhs)

end
end Transport
