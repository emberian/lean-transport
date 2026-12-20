module
public import Transport.EUnif
public meta import Lean
public meta import Transport.Parametricity

/-!
# Committed and best-first proof search

Safe rules are deterministic. A queue entry contains the complete proof state for a
branch, including assignments shared between siblings. Only a fully solved branch or
the best partial result is restored. Use `set_option trace.Transport.search true` to
see which rules are committed and which alternatives are queued.
-/

namespace Transport
public meta section
open Lean Meta Elab Tactic Parametricity

structure ZipCfg where
  maxNodes : Nat := 128
  maxDepth : Nat := 12
  unif : EUnifCfg := {}

namespace Search

initialize registerTraceClass `Transport.search

structure Rule where
  name : Name
  safe : Bool
  priority : Nat := 100
  deriving BEq, Inhabited

initialize rules : SimpleScopedEnvExtension Rule (Array Rule) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun rs r => (rs.filter (·.name != r.name)).push r
  }

syntax (name := zip_rule) "zip_rule" (num)? : attr

initialize registerBuiltinAttribute {
  name := `zip_safe
  descr := "Commit immediately when this rule applies"
  add := fun name _ kind => rules.add { name, safe := true } kind
}

initialize registerBuiltinAttribute {
  name := `zip_rule
  descr := "Queue an alternative for best-first proof search (higher priority first)"
  add := fun name stx kind => do
    let priority := if stx[1].isNone then 100 else stx[1][0].isNatLit?.getD 100
    rules.add { name, safe := false, priority } kind
}

private structure Task where
  goal : MVarId
  ancestors : List Expr := []

private structure Node where
  tasks : List Task
  saved : Meta.SavedState
  cost : Nat := 0
  steps : Nat := 0

private def applyRule (cfg : ZipCfg) (task : Task) (r : Rule) :
    MetaM (Option (List Task)) := commitWhenSomeNoEx? do
  if task.ancestors.length >= cfg.maxDepth then return none
  let target ← instantiateMVars (← task.goal.getType)
  let path := target :: task.ancestors
  let some goals ← eApply task.goal (← mkConstWithFreshMVarLevels r.name) cfg.unif
    | return none
  let mut children := #[]
  for g in goals do
    let ty ← instantiateMVars (← g.getType)
    if path.contains ty then return none
    children := children.push { goal := g, ancestors := path : Task }
  return some children.toList

private def leaf (g : MVarId) (cfg : ZipCfg) : MetaM Bool := g.withContext do
  if ← g.assumptionCore then return true
  let ty ← instantiateMVars (← g.getType)
  if (← isClass? ty).isSome then
    if let some inst ← synthInstance? ty then
      g.assign inst
      return true
  if let some (_, a, b) := ty.eq? then
    if let some p ← eUnify a b cfg.unif then
      g.assign p
      return true
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  if ← isProp ty then return ← eAssumption g cfg.unif
  return false

/-- Saturate every sibling, including those after a blocked premise. No alternative
state is retained for a successful safe rule. -/
private def saturate (cfg : ZipCfg) (safe : Array Rule) (node : Node) (fuel : IO.Ref Nat) :
    MetaM Node := do
  node.saved.restore
  let mut pending := node.tasks
  let mut stuck := #[]
  let mut steps := node.steps
  while !pending.isEmpty && (← fuel.get) > 0 do
    let task :: rest := pending | break
    pending := rest
    if ← task.goal.isAssigned then continue
    fuel.modify (· - 1)
    if ← leaf task.goal cfg then continue
    let mut applied := false
    for r in safe do
      if let some more ← applyRule cfg task r then
        trace[Transport.search] "commit {r.name}"
        pending := more ++ pending
        applied := true
        steps := steps + 1
        break
    if !applied then stuck := stuck.push task
  let tasks ← (stuck.toList ++ pending).filterM fun t => return !(← t.goal.isAssigned)
  return { node with tasks, steps, saved := ← Meta.saveState }

private def run (g : MVarId) (cfg : ZipCfg) : MetaM (List MVarId) := do
  let db := rules.getState (← getEnv)
  let safe := db.filter (·.safe)
  let choices := (db.filter (!·.safe)).toList.mergeSort (·.priority >= ·.priority)
  let start : Node := { tasks := [{ goal := g }], saved := ← Meta.saveState }
  let mut queue : Std.TreeMap Nat Node := {}
  queue := queue.insert 0 start
  let fuel ← IO.mkRef cfg.maxNodes
  let mut serial := 1
  let mut best? : Option Node := none
  while !queue.isEmpty && (← fuel.get) > 0 do
    let some (key, next) := queue.minEntry? | break
    queue := queue.erase key
    let node ← saturate cfg safe next fuel
    if node.tasks.isEmpty then return []
    if best?.all (fun b => node.tasks.length < b.tasks.length ||
        (node.tasks.length == b.tasks.length && node.steps > b.steps)) then
      best? := some node
    -- Explore alternatives on the first premise admitting any. Premises without
    -- rules stay open, allowing independent siblings to make progress.
    for task in node.tasks do
      let mut expanded := false
      for r in choices do
        if serial >= cfg.maxNodes then break
        node.saved.restore
        let some more ← applyRule cfg task r | continue
        trace[Transport.search] "queue {r.name} (priority {r.priority})"
        let cost := node.cost + 1 + 1000000 / (r.priority + 1)
        let tasks := more ++ node.tasks.filter (·.goal != task.goal)
        let child := { tasks, saved := ← Meta.saveState, cost, steps := node.steps + 1 : Node }
        queue := queue.insert (cost * (cfg.maxNodes + 1) + serial) child
        serial := serial + 1
        expanded := true
      if expanded then break
  let result := best?.getD start
  result.saved.restore
  return result.tasks.map (·.goal)

end Search

def zipSearch (g : MVarId) (cfg : ZipCfg := {}) : MetaM (List MVarId) :=
  g.withContext <| Search.run g cfg

private def evalZip (suggest : Bool) : TacticM Unit := withMainContext do
  let initial ← Tactic.saveState
  let g ← getMainGoal
  let goals ← zipSearch g
  unless ← g.isAssigned do throwTacticEx `zip g "no applicable rule"
  if suggest then
    let proof ← instantiateMVars (mkMVar g)
    TryThis.addExactSuggestion (← getRef) proof (addSubgoalsMsg := true)
      (checkState? := some initial) (tacticErrorAsInfo := true)
  replaceMainGoal goals

elab &"zip" : tactic => evalZip false
elab "zip?" : tactic => evalZip true

/-- Discharge a grade using local evidence, instances or registered search rules. -/
def eliminateDomRng (ty : Expr) : MetaM (Option Expr) := commitWhenSomeNoEx? do
  let p ← mkFreshExprSyntheticOpaqueMVar ty
  let goals ← zipSearch p.mvarId! { maxNodes := 24, maxDepth := 6 }
  unless goals.isEmpty do return none
  return some (← instantiateMVars p)

elab "eliminate_domrng" : tactic => liftMetaFinishingTactic fun g => g.withContext do
  let some p ← eliminateDomRng (← g.getType) | throwTacticEx `eliminate_domrng g
  g.assign p

end
end Transport

/-! ## Default representations for one-sided transfer -/

namespace Transport.Transfer
open Parametricity
@[expose] public section

/-- Read an array as its list of elements. Explicit relations take precedence. -/
def Elements {α : Type _} : Rel (List α) (Array α) := fun xs ys => xs = ys.toList

instance {α : Type _} : RightTotal (@Elements α) := ⟨fun ys => ⟨ys.toList, rfl⟩⟩
instance {α : Type _} : LeftTotal (@Elements α) :=
  ⟨fun xs => ⟨xs.toArray, by simp [Elements]⟩⟩
instance {α : Type _} : RightUnique (@Elements α) := by
  constructor
  rintro xs ⟨ys⟩ ⟨zs⟩ h k
  exact congrArg Array.mk (Eq.trans (Eq.symm h) k)
instance {α : Type _} : LeftUnique (@Elements α) :=
  ⟨fun _ _ _ h k => Eq.trans h (Eq.symm k)⟩

@[parametric] theorem size {α : Type _} :
    Rel.arr (@Elements α) Eq List.length Array.size := by
  rintro _ ys rfl
  simp

@[parametric] theorem push {α : Type _} :
    Rel.arr (@Elements α) (Rel.arr Eq Elements) (fun xs x => xs ++ [x]) Array.push := by
  rintro _ ys rfl _ x rfl
  simp [Elements]

@[parametric] theorem toList {α : Type _} :
    Rel.arr (@Elements α) Eq id Array.toList := fun _ _ h => h

@[parametric] theorem toArray {α : Type _} :
    Rel.arr Eq (@Elements α) id List.toArray := by
  rintro _ ys rfl
  simp [Elements]

@[parametric] theorem map {α β : Type _} :
    Rel.arr (Rel.arr Eq Eq) (Rel.arr (@Elements α) (@Elements β)) List.map Array.map := by
  intro f g h xs ys e
  have fg : f = g := funext fun x => h x x rfl
  simp [Elements] at e ⊢
  rw [e, fg]

@[parametric] theorem append {α : Type _} :
    Rel.arr (@Elements α) (Rel.arr Elements Elements) (· ++ ·) (· ++ ·) := by
  rintro _ ys rfl _ zs rfl
  simp [Elements]

/-- A byte array has the same elements as its data array. -/
def Bytes : Rel (List UInt8) ByteArray := fun xs ys => xs = ys.data.toList

instance : RightTotal Bytes := ⟨fun ys => ⟨ys.data.toList, rfl⟩⟩
instance : LeftTotal Bytes := ⟨fun xs => ⟨⟨xs.toArray⟩, by simp [Bytes]⟩⟩
instance : LeftUnique Bytes := ⟨fun _ _ _ h k => Eq.trans h (Eq.symm k)⟩
instance : RightUnique Bytes := by
  constructor
  rintro xs ⟨⟨ys⟩⟩ ⟨⟨zs⟩⟩ h k
  exact congrArg (fun zs => ByteArray.mk (Array.mk zs)) (Eq.trans (Eq.symm h) k)

@[parametric] theorem byteSize : Rel.arr Bytes Eq List.length ByteArray.size := by
  rintro _ ⟨⟨ys⟩⟩ rfl
  rfl

@[parametric] theorem bytePush :
    Rel.arr Bytes (Rel.arr Eq Bytes) (fun xs x => xs ++ [x]) ByteArray.push := by
  rintro _ ⟨⟨ys⟩⟩ rfl _ x rfl
  simp [Bytes, ByteArray.data_push]

end
end Transport.Transfer

namespace Transport
public meta section
open Lean Meta Elab Tactic Parametricity

namespace Transfer

private structure Ctx where
  rels : Array Expr
  binds : Array RelBind := #[]

private def endpoints (r : Expr) : MetaM (Option (Expr × Expr)) := do
  let .forallE _ a rest _ ← whnf (← inferType r) | return none
  if rest.hasLooseBVars then return none
  let .forallE _ b (.sort .zero) _ ← whnf rest | return none
  return some (a, b)

/-- Match only the concrete endpoint. Instantiate a polymorphic registration afresh
at each use, including when two binders have different element types. -/
private def matchBase (r b : Expr) : MetaM (Option (Expr × Expr)) :=
  commitWhenSomeNoEx? do
    let mut r ← if r.isConst then mkConstWithFreshMVarLevels r.constName! else pure r
    for _ in [:16] do
      if let some (a, b') ← endpoints r then
        unless ← withReducibleAndInstances (isDefEq b b') do return none
        r ← instantiateMVars r
        if r.hasMVar then return none
        return some (← instantiateMVars a, r)
      let .forallE _ d _ _ ← inferType r | return none
      r := mkApp r (← mkFreshExprMVar d)
    return none

private partial def sourceType (ctx : Ctx) (b : Expr) : MetaM (Expr × Expr) := do
  for r in ctx.rels do
    if let some p ← matchBase r b then return p
  if b.isAppOfArity ``Array 1 then
    let elem := b.appArg!
    let (a, r) ← sourceType ctx elem
    if a == elem then return (← mkAppM ``List #[elem], ← mkAppOptM ``Elements #[elem])
    return (← mkAppM ``Array #[a], ← mkAppM ``ArrayRel #[r])
  if b.isConstOf ``ByteArray then return (← mkAppM ``List #[mkConst ``UInt8], mkConst ``Bytes)
  if let some n := b.getAppFn.constName? then
    let factory := n ++ `rel
    if #[``List, ``Option, ``Prod, ``Sum, ``Except].contains n ||
        ctx.rels.any (·.isConstOf factory) then
      let pairs ← b.getAppArgs.mapM (sourceType ctx)
      let a := mkAppN b.getAppFn (pairs.map Prod.fst)
      let rels := (pairs.map Prod.snd) ++ ctx.rels
      let (r, _) ← ((synthTypeRel a b).run { rels }).run #[]
      return (a, r)
  return (b, ← mkAppOptM ``Eq #[b])

private def castProof (h expected : Expr) : MetaM Expr := do
  let actual ← inferType h
  if ← isDefEq actual expected then return h
  let some eq ← eUnify actual expected | throwError "expected {expected}, obtained {actual}"
  mkEqMP eq h

private def choose (pol : Polarity) (pos neg bi : Name) : Name :=
  match pol with
  | .pos => pos
  | .neg => neg
  | .bi => bi

private def predRel (pol : Polarity) : Expr :=
  mkConst (choose pol ``PropImp ``PropRevImp ``PropIff)

private def grade (t : Expr) : MetaM Expr := do
  if let some h ← eliminateDomRng t then return h
  throwError "missing transfer evidence for {t}"

/-- Apply a bridge to the relational translation of each operand. Instantiation of
the concrete side precedes solving shared abstract parameters and grade obligations. -/
private def bridge (pull : Expr → MetaM RelBind) (name : Name) (b : Expr) : MetaM RelBind := do
  let c ← mkConstWithFreshMVarLevels name
  let (xs, bis, ty) ← forallMetaTelescope (← inferType c)
  unless ty.getAppNumArgs >= 2 do failure
  let mut rel := ty.appFn!.appFn!
  let mut a := ty.appFn!.appArg!
  let rhs := ty.appArg!.eta
  let skip := rhs.getAppNumArgs
  unless skip <= b.getAppNumArgs do failure
  let args := b.getAppArgs
  let op := mkAppN b.getAppFn (args.extract 0 skip)
  unless ← isDefEq rhs op do failure
  let mut proof := mkAppN c xs
  for arg in args.extract skip do
    rel ← instantiateMVars rel
    unless rel.isAppOfArity ``Rel.arr 6 do failure
    let r := rel.appFn!.appArg!
    let v ← pull arg
    let h ← castProof v.hab (mkApp2 r v.a arg)
    proof := mkApp3 proof v.a arg h
    a := (mkApp a v.a).headBeta
    rel := rel.appArg!
  -- Pointwise bridges can have explicit premises, e.g. R x y → S (f x) (g y).
  for x in xs, bi in bis do
    if ← x.mvarId!.isAssigned then continue
    if bi.isInstImplicit then continue
    let t ← instantiateMVars (← inferType x)
    unless ← isProp t do continue
    let h? ← observing? do
      unless t.getAppNumArgs >= 2 && !t.appArg!.hasExprMVar && t.appArg! != b do failure
      let v ← pull t.appArg!
      castProof v.hab t
    let h ← match h? with
      | some h => pure h
      | none => grade t
    x.mvarId!.assign h
  for x in xs, bi in bis do
    if ← x.mvarId!.isAssigned then continue
    if bi.isInstImplicit then
      let t ← instantiateMVars (← inferType x)
      let inst ← if ← isProp t then grade t else synthInstance t
      x.mvarId!.assign inst
  proof ← instantiateMVars proof
  if proof.hasMVar then failure
  return { a := ← instantiateMVars a, b, rel := ← instantiateMVars rel, hab := proof }

private def relatorNames (pol : Polarity) (b : Expr) : Array Name := Id.run do
  if b.isAppOf ``Eq then return #[choose pol ``rel_eq_pos ``rel_eq_neg ``rel_eq_bi]
  if b.isAppOf ``Ne then return #[choose pol ``rel_ne_pos ``rel_ne_neg ``rel_ne_bi]
  if b.isAppOf ``LE.le then return #[choose pol ``rel_le_pos ``rel_le_neg ``rel_le_bi]
  if b.isAppOf ``LT.lt then return #[choose pol ``rel_lt_pos ``rel_lt_neg ``rel_lt_bi]
  return #[]

private def mkBindingView (a b r h : Expr) : RelBind := ⟨a, b, r, h⟩

private def bindPair {α : Type} (ctx : Ctx) (n : Name) (bTy : Expr)
    (k : Ctx → RelBind → MetaM α) : MetaM α := do
  let (aTy, r) ← sourceType ctx bTy
  withLocalDeclD n aTy fun a => withLocalDeclD n bTy fun b =>
    withLocalDeclD `related (mkApp2 r a b) fun h => do
      let v := mkBindingView a b r h
      k { ctx with binds := ctx.binds.push v } v

private partial def pullTerm (ctx : Ctx) (b : Expr) (pol : Polarity := .pos)
    (depth : Nat := 48) : MetaM RelBind := withIncRecDepth do
  if depth == 0 then throwError "bridge recursion limit at {b}"
  let b := b.consumeMData.headBeta
  for v in ctx.binds do
    if v.b == b then return v
  let pull := fun t => pullTerm ctx t .pos (depth - 1)
  if b.isLambda then
    return ← bindPair ctx b.bindingName! b.bindingDomain! fun ctx v => do
      let body ← pullTerm ctx (b.bindingBody!.instantiate1 v.b) .pos (depth - 1)
      let a ← mkLambdaFVars #[v.a] body.a
      let r ← mkAppM ``Rel.arr #[v.rel, body.rel]
      let h ← mkLambdaFVars #[v.a, v.b, v.hab] body.hab
      return mkBindingView a b r h
  let entries := parametricExt.getState (← getEnv) ++ builtinParametricDecls
  let head := b.getAppFn.constName?
  let mut names := relatorNames pol b
  for entry in entries do
    if entry.concHead?.isNone || entry.concHead? == head then
      names := names.push entry.declName
  for name in names do
    if let some v ← observing? (bridge pull name b) then return v
  -- Unchanged heads (including arithmetic and predicates) act by congruence
  -- on arguments that have actually transported by equality.
  let mut a := b.getAppFn
  let mut h ← mkEqRefl a
  for arg in b.getAppArgs do
    if (← isType arg) || (← isProof arg) then
      a := mkApp a arg
      h ← mkCongrFun h arg
    else
      let v ← pull arg
      unless ← isDefEq (← inferType v.a) (← inferType arg) do
        throwError "no matching @[parametric] bridge for {b.getAppFn} at argument {arg}"
      let eq ← castProof v.hab (← mkEq v.a arg)
      a := mkApp a v.a
      h ← mkCongr h eq
  return mkBindingView a b (← mkAppOptM ``Eq #[← inferType b]) h

private def quantRule (ex guarded : Bool) (pol : Polarity) : Name :=
  match ex, guarded with
  | false, false => choose pol ``transfer_forall ``transfer_forall_rev ``transfer_forall_iff
  | false, true => choose pol ``transfer_forall_domain ``transfer_forall_domain_rev ``transfer_forall_domain_iff
  | true, false => choose pol ``transfer_exists ``transfer_exists_rev ``transfer_exists_iff
  | true, true => choose pol ``transfer_exists_with_valid ``transfer_exists_domain_rev ``transfer_exists_domain_iff

/-- Instantiate the grade binders separately, allowing search rules and local facts
to discharge them even when there is no global instance. -/
private def applyQuant (name : Name) (v : RelBind) (valid? : Option Expr) (p q h : Expr) :
    MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels name
  let (xs, bis, _) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq xs[2]! v.rel do failure
  if let some valid := valid? then
    unless ← isDefEq xs[3]! valid do failure
  for x in xs, bi in bis do
    if bi.isInstImplicit then
      let inst ← grade (← instantiateMVars (← inferType x))
      x.mvarId!.assign inst
  let params := xs.extract 0 (xs.size - 3)
  instantiateMVars (mkApp3 (mkAppN c params) p q h)

private abbrev Pull := Ctx → Polarity → Expr → MetaM (Expr × Expr)

private def quant (pull : Pull) (ctx : Ctx) (pol : Polarity) (ex : Bool)
    (n : Name) (ty body : Expr) : MetaM (Expr × Expr) :=
  bindPair ctx n ty fun inner v => do
    let q := body.instantiate1 v.b
    let attempt (guard? : Option Expr) (t : Expr) : MetaM (Expr × Expr) := do
      let (s, h) ← pull inner pol t
      if s.containsFVar v.b.fvarId! || s.containsFVar v.hab.fvarId! then
        throwError "an operation on {v.b} has no abstract bridge"
      let p ← mkLambdaFVars #[v.a] s
      let pred ← mkLambdaFVars #[v.b] t
      let h ← mkLambdaFVars #[v.a, v.b, v.hab] h
      let valid? ← guard?.mapM fun g => mkLambdaFVars #[v.b] g
      let pr ← applyQuant (quantRule ex valid?.isSome pol) v valid? p pred h
      let source ← if ex then mkAppM ``Exists #[p] else mkForallFVars #[v.a] s
      return (source, pr)
    if ex && q.isAppOfArity ``And 2 then
      if let some res ← observing? (attempt (some q.appFn!.appArg!) q.appArg!) then return res
    if !ex && q.isArrow then
      if let some res ← observing? (attempt (some q.bindingDomain!) q.bindingBody!) then return res
    attempt none q

private def atomic (ctx : Ctx) (pol : Polarity) (q : Expr) : MetaM (Expr × Expr) := do
  let v ← pullTerm ctx q pol
  let r ← instantiateMVars v.rel
  let want := mkApp2 (predRel pol) v.a q
  if ← isDefEq (← inferType v.hab) want then return (v.a, v.hab)
  let iff ← if r.isAppOfArity ``Eq 1 then mkAppM ``Iff.of_eq #[v.hab]
            else castProof v.hab (mkApp2 (mkConst ``Iff) v.a q)
  match pol with
  | .bi => return (v.a, iff)
  | .pos => return (v.a, ← mkAppM ``propIff_to_imp #[iff])
  | .neg => return (v.a, ← mkAppM ``propIff_to_revImp #[iff])

private partial def pullProp (ctx : Ctx) (pol : Polarity) (q : Expr) :
    MetaM (Expr × Expr) := withIncRecDepth do
  let q := q.consumeMData.headBeta
  if let .forallE n ty body _ := q then
    if q.isArrow && (← isProp ty) then
      let (a, h) ← pullProp ctx pol.flip ty
      let (b, k) ← pullProp ctx pol body
      return (← mkArrow a b, ← mkAppM (choose pol ``rel_imp_pos ``rel_imp_neg ``rel_imp_bi) #[h, k])
    return ← quant pullProp ctx pol false n ty body
  if q.isAppOfArity ``Exists 2 then
    let f := q.appArg!
    if f.isLambda then
      return ← quant pullProp ctx pol true f.bindingName! f.bindingDomain! f.bindingBody!
    return ← quant pullProp ctx pol true `x q.appFn!.appArg! (mkApp f (.bvar 0))
  if q.isAppOfArity ``Not 1 then
    let (a, h) ← pullProp ctx pol.flip q.appArg!
    return (mkNot a, ← mkAppM (choose pol ``rel_not_pos ``rel_not_neg ``rel_not_bi) #[h])
  for (op, rule) in #[
      (``And, choose pol ``rel_and_pos ``rel_and_neg ``rel_and_bi),
      (``Or, choose pol ``rel_or_pos ``rel_or_neg ``rel_or_bi),
      (``Iff, choose pol ``rel_iff_pos ``rel_iff_neg ``rel_iff_bi)] do
    if q.isAppOfArity op 2 then
      let sub := if op == ``Iff then Polarity.bi else pol
      let (a, h) ← pullProp ctx sub q.appFn!.appArg!
      let (b, k) ← pullProp ctx sub q.appArg!
      return (mkApp2 (mkConst op) a b, ← mkAppM rule #[h, k])
  atomic ctx pol q

private def context (rels : Array Expr) : MetaM Ctx := do
  let rs ← (parametricRelExt.getState (← getEnv)).mapM mkConstWithFreshMVarLevels
  return { rels := rels ++ rs }

/-- Solve the source metavariable by matching the type of the synthesized implication.
Reject unresolved parameters, escaping locals and vacuous identity transfers. -/
def synthesize (target : Expr) (rels : Array Expr := #[]) : MetaM (Expr × Expr) := commitIfNoEx do
  let source ← mkFreshExprMVar (mkSort .zero)
  let (proposal, pr) ← pullProp (← context rels) .pos target
  let pr ← instantiateMVars pr
  check pr
  unless ← isDefEq (← inferType pr) (mkApp2 (mkConst ``PropImp) source target) do
    throwError "invalid transfer witness for {target}"
  unless ← isDefEq source proposal do throwError "inconsistent abstract proposition"
  let p ← Core.betaReduce (← instantiateMVars source)
  if p.hasMVar || pr.hasMVar then throwError "transfer left unresolved parameters in {p}"
  if (← EUnif.progressKey p) == (← EUnif.progressKey target) then
    throwError "transfer made no change. Supply a relation or register an operation with @[parametric]"
  return (p, pr)

private def eval (suggest : Bool) (rels : Array (TSyntax `term)) : TacticM Unit :=
  withMainContext do
    let rs ← rels.mapM fun stx => elabTerm stx none (mayPostpone := false)
    let ctx ← context rs
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    -- Generalize represented locals and their dependent hypotheses together.
    let mut ids := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet || !target.containsFVar d.fvarId then continue
      if rs.any (·.containsFVar d.fvarId) then continue
      let (a, _) ← sourceType ctx d.type
      if a != d.type then ids := ids.push d.fvarId
    let (_, g) ← g.revert ids
    let out ← g.withContext do
      let (p, imp) ← synthesize (← g.getType) rs
      if suggest then logInfo m!"Abstract goal{indentExpr p}"
      let hole ← mkFreshExprSyntheticOpaqueMVar p (← g.getTag)
      g.assign (mkApp imp hole)
      return hole.mvarId!
    replaceMainGoal [out]

syntax (name := transferTac) &"transfer" ("[" term,* "]")? : tactic
syntax (name := transferQueryTac) "transfer?" ("[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| transfer $[ [ $rs,* ] ]?) => eval false ((rs.map (·.getElems)).getD #[])
  | `(tactic| transfer? $[ [ $rs,* ] ]?) => eval true ((rs.map (·.getElems)).getD #[])

end Transfer
end
end Transport
