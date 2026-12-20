module
public import Transport.Repair
public import Transport.BnfCore
public meta import Lean

/-!
# Computational lifts and dependency checks

Function arguments require a decoder that agrees on related inputs. Results
require an encoder producing a related value. No global choice of witnesses
from a Prop-valued totality instance is involved.
-/

namespace Transport.Parametricity
@[expose] public section

attribute [class] HasG2a HasG2b HasM3

universe u v w z

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  {R : Rel A B} {S : Rel C D}

instance : HasG2a (@Eq A) := ⟨id, fun _ _ h => h⟩
instance : HasG2b (Rel.inv (@Eq A)) := ⟨id, fun _ _ h => Eq.symm h⟩
instance (f : A → B) : HasG2a (Rel.graph f) := ⟨f, fun _ _ h => h⟩
instance (f : B → A) : HasG2b (Rel.inv (Rel.cograph f)) := ⟨f, fun _ _ h => Eq.symm h⟩
instance [h : HasM3 R] : HasG2a R := h.toHasG2a
instance [h : HasM3 R] : HasG2b R := h.toHasG2b
instance [d : HasG2b R.inv] [e : HasG2a S] : HasG2a (Rel.arr R S) :=
  HasG2a.arr d e
instance [e : HasG2a R] [d : HasG2b S.inv] : HasG2b (Rel.arr R S).inv where
  map g x := d.map (g (e.map x))
  g2b _ _ h := funext fun x => d.g2b _ _ (h x _ (e.g2a _ _ rfl))

/-- A decoder can be arbitrary outside the valid domain. -/
class PartialRetraction (R : Rel A B) (encode : outParam (A → B))
    (decode : outParam (B → A)) : Prop where
  encode_rel : ∀ a, R a (encode a)
  decode_rel : ∀ a b, R a b → decode b = a

instance {e : A → B} {d : B → A} [h : PartialRetraction R e d] : HasG2a R :=
  ⟨e, by rintro x _ rfl; exact h.encode_rel x⟩
instance {e : A → B} {d : B → A} [h : PartialRetraction R e d] : HasG2b R.inv :=
  ⟨d, fun y x => h.decode_rel x y⟩

instance {e : A → B} {d : B → Option A} [h : PartialGalois R e d] : HasG2a R :=
  ⟨e, by rintro x _ rfl; exact h.encode_rel x⟩
instance {e : A → B} {d : B → Option A} [h : PartialGalois R e d] [Inhabited A] :
    HasG2b R.inv where
  map y := (d y).getD default
  g2b y x hxy := by rw [(h.decode_some_iff x y).mpr hxy]; rfl

/-- General partial connections need domain evidence. At equality both
    domains are total, and the Galois property gives exactly this decoder. -/
theorem PartialGaloisConn.retraction {e : A → B} {d : B → A}
    (g : PartialGaloisConn Eq Eq e d) : PartialRetraction (galoisRel Eq Eq d) e d where
  encode_rel x := ⟨⟨_, rfl⟩, (g.galoisProp x _ ⟨_, rfl⟩ ⟨_, rfl⟩).mpr rfl⟩
  decode_rel _ _ h := h.2.symm

def liftMap (R : Rel A B) [e : HasG2a R] (x : A) : B := e.map x

theorem liftMap_rel (R : Rel A B) [e : HasG2a R] (x : A) :
    R x (liftMap R x) := e.g2a _ _ rfl

theorem decodeGraph (d : HasG2b R.inv) (x : A) (y : B) (h : R x y) (z : A)
    (k : Rel.graph d.map y z) : x = z := (d.g2b y x h).symm.trans k

end
end Transport.Parametricity

namespace Transport.BNF
open Lean Meta Elab Command Parametricity
@[expose] public section

-- Instantiate the same laws for the existing built-ins once. Composition
-- with the graph of a decoder is contained in equality, so the resulting
-- decoder works even for noncanonical and partially valid representations.
run_cmd do
  for n in #[``List, ``Option, ``Array, ``Prod, ``Sum, ``Except] do
    let p ← liftTermElabM (inspect n true)
    p.laws
    let bind := p.params ["A","B"] ++ " " ++ p.bind "R" "A" "B" false true
    let rs := vars "R" p.k
    let r := p.rel rs .self
    let ms := vars "m" p.k
    let fs := ms.map fun m => s!"{m}.map"
    let ins := fun g xs => words (ms.zipWith (fun m r => s!"[{m} : {g} {r}]") xs)
    let laws := root p.stem
    emit s!"instance {laws}.encode {bind} {ins "HasG2a" rs} : HasG2a {r} where
      map := {p.mapper fs .self}
      g2a x y h := by
        subst y
        exact {laws}.map_related {words fs} {words rs} {words (ms.map fun m => s!"(fun a => {m}.g2a a _ rfl)")} x"
    let gs := graphs fs
    let eq := words (equalities p.k)
    let proof := words (ms.map fun m => s!"(decodeGraph {m})")
    let graph := words (ms.map fun _ => "(fun _ => rfl)")
    emit s!"instance {laws}.decode {bind} {ins "HasG2b" (inverses p.k)} : HasG2b (Rel.inv {r}) where
      map := {p.mapper fs .self}
      g2b y x h :=
        Eq.symm ({laws}.rel_same {eq} {words (ms.map fun _ => "(fun _ _ e => e)")} x _
          ({laws}.rel_join {words rs} {words gs} {eq} {proof} x y h _
            ({laws}.map_related {words fs} {words gs} {graph} y)))"

end
end Transport.BNF

namespace Transport.Parametricity

public meta section
open Lean Meta Elab Command

/-- Shared entry point for representation changes and definition lifting. -/
def registeredRel (A B : Expr) (explicitRels : Array Expr := #[]) : MetaM Expr := do
  let rels ← (parametricRelExt.getState (← getEnv)).mapM mkConstWithFreshMVarLevels
  let (r, _) ← ((synthTypeRel A B).run { rels := explicitRels ++ rels }).run #[]
  instantiateMVars r

syntax (name := liftDef) "#lift_def " ident " : " term " from " ident (" via " term)? : command

private def explicitTerm (e : Expr) : TermElabM Term :=
  withOptions (fun o => (pp.explicit.set o true).setBool `pp.fieldNotation false) <|
    PrettyPrinter.delab e

-- Project *during elaboration*. Leaving cfg.2 in the emitted body would
-- keep both implementations reachable from the executable declaration.
private def specialize? (old : Ident) (configStx : Term) :
    TermElabM (Option (Term × Term × Term)) := do
  if !configStx.raw.isIdent then return none
  let cfg ← Term.elabTermAndSynthesize configStx none
  let tp ← inferType cfg
  let co := tp.isAppOf ``CoalgConfig
  unless co || tp.isAppOf ``AlgConfig do return none
  let pair ← whnf cfg
  unless pair.isAppOfArity ``Prod.mk 4 do
    throwErrorAt configStx "expected a transparent pair of (co)algebras"
  let target ← explicitTerm pair.appArg!
  let f ← Term.elabTermAndSynthesize old none
  let some body ← unfoldDefinition? f | throwErrorAt old "expected a transparent definition"
  let op := if co then ``FinalPCoalg.corec else ``InitPAlg.fold
  unless body.isAppOfArity op 6 do
    throwErrorAt old "expected a definition of the form '{op} source step'"
  let step ← explicitTerm body.appArg!
  if co then
    return some (← `(FinalPCoalg.corec $target $step),
      ← `(Rel.arr Eq (Rel.graph (CoalgConfig.forward $configStx))),
      ← `(CoalgConfig.corec_rel $configStx $step))
  return some (← `(InitPAlg.fold $target $step),
    ← `(Rel.arr (Rel.graph (AlgConfig.forward $configStx)) Eq),
    ← `(AlgConfig.fold_rel $configStx $step))

elab_rules : command
  | `(#lift_def $new:ident : $ty:term from $old:ident $[via $via?:term]?) => do
    let (rhs, r, proof) ← liftTermElabM do
      if let some configStx := via? then
        if let some native ← specialize? old configStx then return native
      let f ← Term.elabTermAndSynthesize old none
      let A ← inferType f
      let B ← Term.elabType ty
      let R ← match via? with
        | some stx => do
          let expected ← mkAppM ``Rel #[A, B]
          if !stx.raw.isIdent then Term.elabTermEnsuringType stx (some expected)
          else
            let given ← Term.elabTermAndSynthesize stx none
            if ← isDefEq (← inferType given) expected then pure given
            else
              let r ← registeredRel A B #[given]
              unless (r.find? (· == given)).isSome do
                throwErrorAt stx "the supplied relation does not occur in the lifted signature"
              pure r
        | none => registeredRel A B
      let R ← instantiateMVars R
      discard <| synthInstance (← mkAppM ``HasG2a #[R])
      let r ← explicitTerm R
      return (← `(liftMap $r $old), r, ← `(liftMap_rel $r $old))
    let relName := mkIdent (new.getId.getPrefix ++
      Name.mkSimple (old.getId.getString! ++ "_" ++ new.getId.getString! ++ "_rel"))
    let eqName := mkIdent (new.getId ++ `code)
    elabCommand (← `(def $new : $ty := $rhs))
    elabCommand (← `(@[parametric] theorem $relName : $r $old $new := $proof))
    elabCommand (← `(@[simp] theorem $eqName : $new = $rhs := rfl))


syntax (name := registerFastImpl) "#register_fast_impl " ident ident (" := " term)? : command

elab_rules : command
  | `(#register_fast_impl $spec:ident $impl:ident $[:= $proof?:term]?) => do
    let name := mkIdent (impl.getId ++ `csimp)
    let proof ← proof?.getDM (pure (← `(rfl)))
    elabCommand (← `(@[csimp] theorem $name : @$spec = @$impl := $proof))

private partial def irRefs (b : IR.FnBody) : StateM NameSet Unit := do
  match b with
  | .vdecl _ _ e rest =>
    match e with
    | .fap f _ | .pap f _ => modify (·.insert f)
    | .ctor i _ | .reuse _ i _ _ => modify (·.insert i.name)
    | _ => pure ()
    irRefs rest
  | .jdecl _ _ v rest => irRefs v; irRefs rest
  | .case tid _ _ alts =>
    modify (·.insert tid)
    for a in alts do
      if let .ctor i _ := a then modify (·.insert i.name)
      irRefs a.body
  | other => unless other.isTerminal do irRefs other.body

/-- Breadth-first, with sharing of reverse paths. Never accept on fuel exhaustion. -/
private def scarPath (root : Name) (retired : NameSet) (deps : Name → NameSet) :
    Option (List Name) := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut pending := #[(root, [root])]
  let mut i := 0
  while h : i < pending.size do
    let (n, path) := pending[i]
    if retired.contains n then return some path.reverse
    for dep in deps n do
      unless seen.contains dep do
        seen := seen.insert dep
        pending := pending.push (dep, dep :: path)
    i := i + 1
  return none

syntax (name := assertNoScar) "#assert_no_scar " ident+ " in " ident+ : command

elab_rules : command
  | `(#assert_no_scar $[$rs:ident]* in $[$ts:ident]*) => do
    let retired := NameSet.ofList (← liftCoreM <| rs.toList.mapM (fun (r : Ident) => realizeGlobalConstNoOverloadWithInfo r))
    for t in ts do
      let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
      let k := (← getEnv).setExporting false |>.toKernelEnv
      if let some path := scarPath root retired (fun n =>
          ((k.find? n).map ConstantInfo.getUsedConstantsAsSet).getD {}) then
        throwErrorAt t "kernel scar: {String.intercalate " → " (path.map toString)}"
      liftCoreM <| Compiler.LCNF.resumeCompilation root {}
      let env := (← getEnv).setExporting false
      if let some path := scarPath root retired (fun n => Id.run do
          let refs := NameSet.ofList (Compiler.getImplementedBy? env n).toList
          if let some (.fdecl (body := b) ..) := IR.findEnvDecl env n then
            return ((irRefs b).run refs).2
          return refs) then
        throwErrorAt t "IR scar: {String.intercalate " → " (path.map toString)}"
      if (← liftCoreM <| Compiler.LCNF.shouldGenerateCode root) &&
          !isNoncomputable env root && (IR.findEnvDecl env root).isNone then
        throwErrorAt t "no compiled IR available for '{root}'"

end
end Transport.Parametricity
