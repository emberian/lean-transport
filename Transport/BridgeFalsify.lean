module
public import Lean

/-!
# Bounded screening of closed bridge obligations

Candidate generation is heuristic. A negative answer requires a closed kernel proof of the
negation of the original proposition, including every antecedent. No declaration is added.
-/

namespace Transport.BridgeFalsify
open Lean Meta

public section

inductive Verdict where
  | falsified | plausible | vacuous_sample | non_executable
  deriving ToJson, FromJson, BEq, Hashable, Ord, Inhabited, Repr

structure Result where
  verdict : Verdict := .non_executable
  counterexample : Option String := none
  testedWitnesses : Nat := 0
  refutationChecked : Bool := false
  reason : Option String := none
  /-- Bindings by telescope position for alpha-equivalent cache hits. -/
  bindings : Array (Nat × String) := #[]
  deriving ToJson, FromJson, Inhabited, Repr

/-- Close over the target and all assumptions, including independent contradictions.
Walk backwards so dependencies in a selected declaration's type and let value are
themselves selected. Never turn a local definition into an unconstrained input. -/
def closeGoal (goal : MVarId) : MetaM Expr := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let mut needed := collectFVars {} target
  let mut binders := #[]
  for x in (← getLCtx).getFVars.reverse do
    let d ← x.fvarId!.getDecl
    let ty ← instantiateMVars d.type
    if needed.fvarSet.contains d.fvarId ||
        (!d.isImplementationDetail && !d.isLet && (← isProp ty)) then
      binders := binders.push x
      needed := collectFVars needed ty
      if let some val := d.value? then needed := collectFVars needed (← instantiateMVars val)
  let prop ← zetaReduce (← instantiateMVars (← mkForallFVars binders.reverse target))
  if prop.hasFVar || prop.hasMVar || prop.hasSorry || !(← isProp prop) then
    throwError "incomplete or non-propositional goal"
  return prop

private def ground (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLooseBVars && !e.hasSorry

/-- Recheck the expected type as part of the kernel application. Inferring a type
for the term alone would not check that it refutes this particular bridge. -/
private def checked (type proof : Expr) : MetaM Bool := do
  if !ground proof || !ground type then return false
  return (Kernel.check (← getEnv) {} (mkApp2 (mkConst ``id [.zero]) type proof)).isOk

private structure Decision where
  value : Bool
  proof : Expr

/-- Reduce under full transparency, including definitions marked irreducible by
the refactor. Fall back to propositional simplification when decide gets stuck. -/
private def evaluate (p : Expr) : MetaM (Option Decision) := withLCtx {} #[] do
  if !ground p then return none
  let reduced ← whnf p
  for q in (if p == reduced then #[p] else #[p, reduced]) do
    try
      let d ← mkDecide q
      let b ← withTransparency .all (whnf d)
      if b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then
        let yes := b.isConstOf ``Bool.true
        let lemmaName := if yes then ``of_decide_eq_true else ``of_decide_eq_false
        let proof := mkApp3 (mkConst lemmaName) q d.appArg! (← mkEqRefl b)
        return some ⟨yes, proof⟩
    catch _ => continue
  let (r, _) ← simp p (← Simp.Context.mkDefault)
  if r.expr.isConstOf ``True then return some ⟨true, ← mkOfEqTrue (← r.getProof)⟩
  if r.expr.isConstOf ``False then return some ⟨false, ← mkOfEqFalse (← r.getProof)⟩
  return none

private def comparisons := [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge]

/-- Expose conjunctions and the heads of named predicates without unfolding
the comparison or membership operations we want to invert. -/
private partial def atoms (p : Expr) : MetaM (Array Expr) := do
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then
    return (← atoms p.appFn!.appArg!) ++ (← atoms p.appArg!)
  if p.isAppOfArity ``Not 1 then return ← atoms p.appArg!
  if let some (_, a, b) := p.eq? then
    let mut out := #[p]
    -- Decompose constructor equalities only at fields of matching types.
    -- In particular, an index may change the type of a dependent field.
    if a.getAppFn == b.getAppFn && (a.hasFVar || b.hasFVar) then
      if let some ctor ← isConstructorAppCore? a then
        for u in a.getAppArgs.drop ctor.numParams, v in b.getAppArgs.drop ctor.numParams do
          if (u.hasFVar || v.hasFVar) && (← isDefEq (← inferType u) (← inferType v)) then
            out := out ++ (← atoms (← mkEq u v))
    return out
  if comparisons.any p.isAppOf || p.isAppOf ``Membership.mem then return #[p]
  let q ← whnf p
  if q.isAppOf ``And || q.isAppOf ``Eq then return ← atoms q
  return #[]

private def numeric (ty : Expr) : Bool :=
  [``Nat, ``Int, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``BitVec].any ty.isAppOf

private def collection (ty : Expr) (xs : List Expr) : MetaM Expr :=
  if ty.isAppOf ``Array then mkArrayLit ty.appArg! xs else mkListLit ty.appArg! xs

private def pushNew (xs : Array Expr) (x : Expr) : Array Expr :=
  if xs.contains x then xs else xs.push x

/-- Invert both sides of comparisons, membership and size constraints. These
are seeds only. The original hypotheses must still hold for each sample. -/
private def seeds (ty focus : Expr) (constraints elems : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for p in constraints do
    let a := p.appFn!.appArg!.consumeMData
    let b := p.appArg!.consumeMData
    if p.isAppOf ``Membership.mem then
      if a == focus && ground b && (ty.isAppOf ``List || ty.isAppOf ``Array) then
        out := pushNew out (← collection ty [b])
        out := pushNew out (← collection ty [b, b])
      if b == focus && ground a then
        if let some vs ← getListLit? a <||> getArrayLit? a then
          for v in vs.take 8 do out := pushNew out v
      continue
    for (lhs, rhs) in [(a, b), (b, a)] do
      unless ground rhs do continue
      if lhs == focus then
        out := pushNew out rhs
        if numeric ty && !(p.isAppOf ``Eq) then
          if let some n ← getNatValue? rhs then
            out := pushNew out (mkNatLit (n + 1))
            out := pushNew out (mkNatLit (n - 1))
          else
            let one ← mkNumeral ty 1
            out := pushNew out (← mkAdd rhs one)
            out := pushNew out (← mkSub rhs one)
      if (lhs.isAppOf ``List.length || lhs.isAppOf ``Array.size || lhs.isAppOf ``String.length)
          && lhs.appArg!.consumeMData == focus then
        if let some n ← getNatValue? rhs then
          for k in [n, n + 1, n - 1] do
            if k > 32 then continue
            if ty.isConstOf ``String then
              out := pushNew out (mkStrLit (String.ofList (List.replicate k 'a')))
            else if let some v := elems[0]? then
              out := pushNew out (← collection ty (List.replicate k v))
  return out

/-- Use every branch before filling in its variations. A large first
constructor or input must not starve subsequent ones. -/
private def interleave {α : Type} [Inhabited α] (rows : Array (Array α)) (limit : Nat) : Array α := Id.run do
  let mut out := #[]
  for j in [:limit] do
    let before := out.size
    for row in rows, i in [:rows.size] do
      if j < row.size then
        -- Vary later fields even if the first pass fills the entire budget.
        out := out.push row[(j + i) % row.size]!
        if out.size == limit then return out
    if before == out.size then break
  return out

private def numbers (ty : Expr) : MetaM (Array Expr) := do
  if ty.isConstOf ``Nat then return #[0, 1, 2, 3, 4, 5, 8, 10, 16, 42, 255].map mkNatLit
  if ty.isConstOf ``Int then return #[0, 1, -1, 2, -2, 3, 5, 8, 16, 42].map mkIntLit
  let mut vs ← #[0, 1, 2, 3, 4, 7, 15, 255].mapM (mkNumeral ty)
  vs := vs.push (← mkSub vs[0]! vs[1]!)
  return vs

private partial def samples (ty : Expr) (focus : Option Expr) (constraints : Array Expr)
    (depth deadline : Nat) : MetaM (Array Expr) := do
  if (← IO.monoMsNow) ≥ deadline || !ground ty then return #[]
  let ty ← whnfD ty
  let isSeq := ty.isAppOf ``List || ty.isAppOf ``Array
  let elems ← if isSeq && depth > 0 then
      samples ty.appArg! none #[] (depth - 1) deadline else pure #[]
  let mut out ← match focus with
    | some x => seeds ty x constraints elems
    | none => pure #[]
  let mut values := #[]
  if numeric ty then values ← numbers ty
  else if ty.isConstOf ``String then values := #["", "a", "b", "aa", "ab", "é"].map mkStrLit
  else if isSeq then
    values := #[← collection ty []]
    for a in elems.take 4 do
      for xs in [[a], [a, a], [a, a, a]] do
        values := values.push (← collection ty xs)
    if let (some a, some b) := (elems[0]?, elems[1]?) then
      for xs in [[a, b], [b, a], [a, b, a]] do values := values.push (← collection ty xs)
  else if let .const name us := ty.getAppFn then
    let env ← getEnv
    if let some (.inductInfo ind) := env.find? name then
      let params := ty.getAppArgs.take ind.numParams
      let fields := if isStructure env name then getStructureFields env name else #[]
      let mut branches := #[]
      for ctor in ind.ctors.take 16 do
        let ci ← getConstInfoCtor ctor
        if ci.numFields > 0 && depth == 0 then continue
        let mut terms := #[mkAppN (mkConst ctor us) params]
        for i in [:ci.numFields] do
          let mut rows := #[]
          let field ← match focus, fields[i]? with
            | some x, some f => some <$> mkProjection x f
            | _, _ => pure none
          let mut byDomain : Std.HashMap Expr (Array Expr) := {}
          for term in terms do
            if (← IO.monoMsNow) ≥ deadline then return out
            let .forallE _ dom _ _ ← whnf (← inferType term) | continue
            let mut args := #[]
            if let some vs := byDomain[dom]? then
              args := vs
            else if ← isProp dom then
              if let some ⟨true, h⟩ ← evaluate dom then args := #[h]
            else
              args ← samples dom field constraints (depth - 1) deadline
            byDomain := byDomain.insert dom args
            rows := rows.push (args.map (mkApp term))
          terms := interleave rows 16
        branches := branches.push (← terms.filterM fun t => do isDefEq (← inferType t) ty)
      values := interleave branches 20
  for v in values do out := pushNew out v
  return out.take 24

private def unavailable (why : String) : Result :=
  { reason := some why }

private def bridgeForm (prop : Expr) : MetaM Expr := do
  let mut form := prop
  if !form.isForall && !form.isAppOf ``Not && !form.isAppOf ``Ne then
    let unfolded ← whnf form
    if unfolded.isForall then form := unfolded
  return form

/-- A cached witness has positional values. Print the names in this goal. -/
def Result.rebind (r : Result) (prop : Expr) : MetaM Result := do
  if r.verdict != .falsified then return r
  forallTelescope (← bridgeForm prop) fun xs _ => do
    let mut parts := #[]
    for (i, value) in r.bindings do
      let some x := xs[i]? | return unavailable "witness binder mismatch"
      let name := (← ppExpr x).pretty
      parts := parts.push s!"{name} := {value}"
    let text := if parts.isEmpty then "(closed goal)" else ", ".intercalate parts.toList
    return { r with counterexample := some text }

private def search (prop : Expr) (deadline : Nat) : MetaM Result := do
  forallTelescope (← bridgeForm prop) fun xs target => do
    let types ← xs.mapM inferType
    let premises ← types.mapM isProp
    let mut constraints := #[]
    for t in types, hyp in premises do
      if hyp then constraints := constraints ++ (← atoms t)
      else if t.isSort || t.isForall then return unavailable "abstract or functional input"
    constraints := constraints ++ (← atoms target)
    let mut rows : Array (Array Expr) := #[#[]]
    let mut unknown := false
    let mut tested := 0
    -- Expand one data binder at a time, checking each intervening proof
    -- binder just before it is needed. At the last binder, test the goal
    -- immediately instead of validating an entire batch before the first hit.
    for i in [:xs.size + 1] do
      if premises[i]? == some true then continue
      let mut next := #[]
      let mut cache : Std.HashMap (Expr × Array Expr) (Array Expr) := {}
      let prev := xs.take i
      for row in rows do
        if (← IO.monoMsNow) ≥ deadline then
          if tested > 0 then return { verdict := .plausible, testedWitnesses := tested }
          return unavailable "sampling budget exhausted"
        let mut args := row
        for j in [row.size:i] do
          let p := types[j]!.replaceFVars (xs.take j) args
          match ← evaluate p with
          | some ⟨true, h⟩ =>
            if ← checked p h then args := args.push h
            else
              unknown := true
              break
          | some ⟨false, _⟩ => break
          | none =>
            unknown := true
            break
        if args.size != i then continue
        if let some x := xs[i]? then
          let dom := types[i]!.replaceFVars prev args
          let cs := constraints.filterMap fun c =>
            if c.containsFVar x.fvarId! then some (c.replaceFVars prev args) else none
          let key := (dom, cs)
          let vs ← match cache[key]? with
            | some vs => pure vs
            | none => samples dom (some x) cs 3 deadline
          cache := cache.insert key vs
          if vs.isEmpty then unknown := true
          next := next.push (vs.map args.push)
          continue
        let some decision ← evaluate (target.replaceFVars xs args) | do
          unknown := true
          continue
        tested := tested + 1
        if decision.value then continue
        let applied := mkAppN (mkBVar 0) args
        let refutation := mkLambda `bridge .default prop (mkApp decision.proof applied)
        unless ← checked (mkNot prop) refutation do
          return unavailable "kernel rejected candidate refutation"
        let mut bindings := #[]
        for v in args, hyp in premises, j in [:args.size] do
          unless hyp do bindings := bindings.push (j, (← ppExpr v).pretty 10000)
        let result : Result := { verdict := .falsified, testedWitnesses := tested
                                 bindings, refutationChecked := true }
        return ← result.rebind prop
      rows := interleave next 48
      if rows.isEmpty then break
    if tested > 0 then return { verdict := .plausible, testedWitnesses := tested }
    if unknown then return unavailable "unsupported input, antecedent or target"
    return { verdict := .vacuous_sample }

/-- Sample a closed proposition in isolation. Use a wall-clock cut-off between
samples and a heartbeat ceiling inside reduction, leaving time for the kernel. -/
def screenBridge (prop : Expr) (budgetMs : Nat := 55) : MetaM Result := withoutModifyingState do
  let deadline := (← IO.monoMsNow) + budgetMs
  tryCatchRuntimeEx (withLCtx {} #[] <| withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 650000 }) do
      unless ground prop && !prop.hasLevelParam && (← isProp prop) do
        return unavailable "expected a closed monomorphic proposition"
      search prop deadline) fun e => do
    if e.isMaxHeartbeat then return unavailable "sampling heartbeat limit"
    return unavailable (← e.toMessageData.toString)

end
end Transport.BridgeFalsify
