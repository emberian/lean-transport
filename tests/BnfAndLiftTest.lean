import Transport

open Transport.Parametricity
namespace Datatypes

structure Packet (α : Type u) (β : Type v) where
  data : Option (List (α × β))
  lookup : Bool → α

#derive_bnf Packet

inductive Tree (α : Type) where
  | empty
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

#derive_bnf Tree

inductive Rose (α : Type) where
  | tip : α → Rose α
  | branch : (Nat → Rose α) → Array (Rose α × Option α) → Rose α

#derive_bnf Rose

variable {A B : Type} {R S : Rel A B}

example : Packet.rel (@Eq A) (@Eq B) = Eq := Packet.rel_eq
example : Rel.arr (Packet.rel R S) (OptionRel (ListRel (ProdRel R S)))
    Packet.data Packet.data := Packet.data_rel R S
example : Rel.arr R (Tree.rel R) Tree.leaf Tree.leaf := Tree.leaf_rel R
example (h : Rel.sub R S) : Rel.sub (Tree.rel R) (Tree.rel S) := Tree.rel_mono h
example : Rel.inv (Tree.rel R) = Tree.rel (Rel.inv R) := Tree.rel_inv R
example : Rose.rel (Rel.comp R R.inv) = Rel.comp (Rose.rel R) (Rose.rel R.inv) :=
  Rose.rel_comp R R.inv
example [LeftTotal R] : LeftTotal (Tree.rel R) := inferInstance
example [RightTotal R] : RightTotal (Packet.rel R R) := inferInstance
example [LeftUnique R] : LeftUnique (Tree.rel R) := inferInstance
example [RightUnique R] : RightUnique (Rose.rel R) := inferInstance
example : Tree.map Nat.succ (.fork (.leaf 4) .empty) = .fork (.leaf 5) .empty := rfl

structure Wrap where
  val : Nat
@[parametric_rel] abbrev wrapRel := Rel.cograph Wrap.val
instance : RightUnique wrapRel where
  rightUnique := by
    rintro n ⟨x⟩ ⟨y⟩ h k
    exact congrArg Wrap.mk (Eq.trans (Eq.symm h) k)
instance : HasG2a wrapRel := ⟨Wrap.mk, by rintro _ _ rfl; rfl⟩

theorem projected (p : Packet Nat Nat) : p.data = p.data := rfl
theorem projected' : ∀ p : Packet Wrap Wrap, p.data = p.data := by
  transport_parametric using projected

def attach (n : Nat) : Tree Nat := .leaf (n+1)
#lift_def wrapped : Wrap → Tree Wrap from attach
example : wrapped ⟨7⟩ = .leaf ⟨8⟩ := rfl
example : Rel.arr wrapRel (Tree.rel wrapRel) attach wrapped := attach_wrapped_rel
example (x : Wrap) : wrapped x = liftMap (Rel.arr wrapRel (Tree.rel wrapRel)) attach x := by simp

def count (xs : List Nat) := xs.length
#lift_def countWrapped : List Wrap → Nat from count via wrapRel
example : countWrapped [⟨3⟩,⟨7⟩] = 2 := rfl

def batch (xs : List Nat) : Option (Array (Nat × Nat)) := some (xs.map fun x => (x,x+1)).toArray
#lift_def wrappedBatch : List Wrap → Option (Array (Wrap × Wrap)) from batch
example : wrappedBatch [⟨2⟩] = some #[(⟨2⟩, ⟨3⟩)] := rfl

end Datatypes

namespace Accounts

@[parametric_rel] def Packed (x : Nat) (y : UInt64) := x = y.toNat ∧ y.toNat < 1024
instance : DomainRightTotal Packed (fun y => y.toNat < 1024) :=
  ⟨fun _ h => ⟨_,rfl,h⟩⟩
instance : RelImpliesValid Packed (fun y => y.toNat < 1024) := ⟨fun _ _ h => h.2⟩
instance : LeftUnique Packed := ⟨fun _ _ _ h k => h.1.trans k.1.symm⟩
instance : RightUnique Packed := ⟨fun _ _ _ h k => UInt64.toNat_inj.mp (h.1.symm.trans k.1)⟩
instance : HasG2b (Rel.inv Packed) := ⟨UInt64.toNat, fun _ _ h => h.1.symm⟩

structure OldAccount where
  balance : Nat
  active : Bool
  ghost : True
structure NewAccount where
  active : Bool
  funds : UInt64

#derive_transport OldAccount NewAccount via [balance ↦ funds]
example : LeftUnique OldAccount_NewAccount_Rel := inferInstance
example : RightUnique OldAccount_NewAccount_Rel := inferInstance
example : DomainRightTotal OldAccount_NewAccount_Rel OldAccount_NewAccount_Rel_Valid := inferInstance
example : RelImpliesValid OldAccount_NewAccount_Rel OldAccount_NewAccount_Rel_Valid := inferInstance
example (y : NewAccount) : OldAccount_NewAccount_Rel_Valid y ↔ y.funds.toNat < 1024 := Iff.rfl
example : ¬ OldAccount_NewAccount_Rel_Valid ⟨false,1024⟩ := by
  unfold OldAccount_NewAccount_Rel_Valid
  decide

def debit (x : OldAccount) := x.balance - 1
#lift_def spend : NewAccount → Nat from debit
example : spend ⟨true,20⟩ = 19 := rfl

theorem sameDebit (x y : OldAccount) (h : x.balance = y.balance) : debit x = debit y :=
  congrArg (· - 1) h

theorem sameSpend : ∀ x : NewAccount, x.funds.toNat < 1024 →
    ∀ y : NewAccount, y.funds.toNat < 1024 → x.funds = y.funds → spend x = spend y := by
  transport_parametric using sameDebit

structure Bounded where
  balance : Nat
  active : Bool
  invariant : balance < 200
#derive_transport Bounded NewAccount via [balance ↦ funds]
example : Bounded_NewAccount_Rel_Valid ⟨true,5⟩ :=
  ⟨5,true,by decide,⟨rfl,by decide⟩,rfl⟩

structure Verbose where
  first : Bool
  comment : Prop
  second : Nat
structure Compact where
  second : Nat
  first : Bool
#derive_transport Verbose Compact
example : RightTotal Verbose_Compact_Rel := inferInstance
example : LeftTotal Verbose_Compact_Rel := inferInstance
example : RightUnique Verbose_Compact_Rel := inferInstance

end Accounts

namespace Galois
structure Raw where
  n : Nat
structure Word where
  val : Nat
def encode (x : Raw) := Word.mk x.n
def decode (w : Word) := Raw.mk w.val
theorem connection : PartialGaloisConn Eq Eq encode decode where
  galoisProp := by
    rintro ⟨x⟩ ⟨y⟩ _ _
    simp [encode,decode]
  monoL := by rintro _ _ rfl; rfl
  monoR := by rintro _ _ rfl; rfl

#derive_transport Raw Word via connection
def tick (x : Raw) : Raw := ⟨x.n+1⟩
#lift_def wordTick : Word → Word from tick
example : wordTick ⟨3⟩ = ⟨4⟩ := rfl
end Galois

namespace Fold
open Transport

inductive OldType
  | base
  | next (n : OldType)

def Pos : Bool → Type
  | false => Empty
  | true => Unit

def base {X : Type} : PolyF Bool Pos X := ⟨false, fun i => nomatch (i : Empty)⟩
def next {X : Type} (x : X) : PolyF Bool Pos X := ⟨true, fun _ => x⟩

theorem map_base {X Y : Type} (f : X → Y) : PolyF.map (B := Pos) f base = base :=
  congrArg (Sigma.mk false) (funext fun i => nomatch (i : Empty))

def oldFold {X : Type} (a : PAlg Bool Pos X) : OldType → X
  | .base => a.op base
  | .next n => a.op (next (oldFold a n))

def oldAlg : InitPAlg Bool Pos OldType where
  alg := ⟨fun ⟨s,k⟩ => match s with
    | false => .base
    | true => .next (k ())⟩
  fold := oldFold
  fold_beta := by
    rintro X a ⟨s,k⟩
    cases s
    · apply congrArg a.op
      exact congrArg (Sigma.mk false) (funext fun i => nomatch (i : Empty))
    · apply congrArg a.op
      exact congrArg (Sigma.mk true) (funext fun i => by cases i; rfl)
  fold_eta := by
    intro X a f h x
    induction x with
    | base => exact (h base).trans (congrArg a.op (map_base f))
    | next n ih =>
      change f (OldType.next n) = a.op (next (oldFold a n))
      rw [← ih]
      exact h (next n)

def newFold {X : Type} (a : PAlg Bool Pos X) : Nat → X
  | 0 => a.op base
  | n+1 => a.op (next (newFold a n))

def newAlg : InitPAlg Bool Pos Nat where
  alg := ⟨fun ⟨s,k⟩ => match s with
    | false => 0
    | true => (k ())+1⟩
  fold := newFold
  fold_beta := by
    rintro X a ⟨s,k⟩
    cases s
    · apply congrArg a.op
      exact congrArg (Sigma.mk false) (funext fun i => nomatch (i : Empty))
    · apply congrArg a.op
      exact congrArg (Sigma.mk true) (funext fun i => by cases i; rfl)
  fold_eta := by
    intro X a f h x
    induction x with
    | zero => exact (h base).trans (congrArg a.op (map_base f))
    | succ n ih =>
      change f (n+1) = a.op (next (newFold a n))
      rw [← ih]
      exact h (next n)

def cfg : AlgConfig Bool Pos OldType Nat := (oldAlg, newAlg)
def toOld : Nat → OldType := cfg.backward
def ofOld : OldType → Nat := cfg.forward

def step : PAlg Bool Pos Nat := ⟨fun ⟨s,k⟩ => match s with
  | false => 3
  | true => (k ()) + 2⟩

#derive_transport OldType Nat via cfg
example : RightTotal OldType_Nat_Rel := inferInstance
def slow : OldType → Nat := oldAlg.fold step
#lift_def repaired : Nat → Nat from slow via cfg
example : repaired 10 = 23 := rfl
theorem correct : Rel.arr (Rel.graph ofOld) Eq (oldAlg.fold step) repaired :=
  slow_repaired_rel

def badRepair (x : Nat) := ofOld (OldType.next (toOld x))
def hiddenRepair := badRepair
/-- error: kernel scar: Fold.hiddenRepair → Fold.badRepair → Fold.toOld -/
#guard_msgs in
#assert_no_scar toOld in hiddenRepair
#assert_no_scar OldType toOld ofOld slow cfg in repaired repaired.code newFold newAlg
/-- error: kernel scar: Fold.badRepair → Fold.toOld -/
#guard_msgs in
#assert_no_scar toOld in badRepair
end Fold

namespace Unfold
open Transport

inductive Retired where
  | stop
  deriving Inhabited

instance : Subsingleton Retired := ⟨by intro x y; cases x; cases y; rfl⟩

def final (X : Type) [Inhabited X] [Subsingleton X] :
    FinalPCoalg Unit (fun _ => Empty) X where
  coalg := ⟨fun _ => ⟨(), Empty.elim⟩⟩
  corec := fun _ _ => default
  corec_out := by
    intro E δ x
    cases δ.out x with
    | mk u k =>
      cases u
      exact congrArg (Sigma.mk ()) (funext fun i => nomatch (i : Empty))
  corec_uniq := fun _ _ _ _ => Subsingleton.elim _ _

def cfg : CoalgConfig Unit (fun _ => Empty) Retired Unit := (final Retired, final Unit)
def seed : PCoalg Unit (fun _ => Empty) Nat := ⟨fun _ => ⟨(), Empty.elim⟩⟩
def original := (final Retired).corec seed
#derive_transport Retired Unit via cfg
#lift_def rebuilt : Nat → Unit from original via cfg
example : rebuilt 42 = () := rfl
#assert_no_scar Retired cfg original in rebuilt rebuilt.code

end Unfold

namespace Code
def spec (n : Nat) := n + 1
@[noinline] def fast (n : Nat) := n.succ
#register_fast_impl spec fast
def caller (n : Nat) := spec n
/-- error: IR scar: Code.caller → Code.fast -/
#guard_msgs in
#assert_no_scar fast in caller

#lift_def copy : Nat → Nat from spec via Rel.arr Eq Eq
example : copy 9 = 10 := rfl
end Code

#print axioms Datatypes.Packet.rel_eq
#print axioms Datatypes.Tree.rel_comp
#print axioms Datatypes.Tree.recOn_rel
#print axioms Accounts.sameSpend
#print axioms Fold.correct
#print axioms Transport.AlgConfig.elim_repair_ok
#print axioms Transport.CoalgConfig.corec_ok
#print axioms Code.fast.csimp

open Lean Meta in
#eval show MetaM Unit from do
  let targets := #[``Datatypes.Packet.rel_eq, ``Datatypes.Packet.rel_split, ``Datatypes.Packet.data_rel,
    ``Datatypes.projected', ``Datatypes.attach_wrapped_rel, ``Datatypes.wrapped.code,
    ``Datatypes.Tree.rel_eq, ``Datatypes.Tree.rel_mono, ``Datatypes.Tree.rel_inv,
    ``Datatypes.Tree.rel_comp, ``Datatypes.Tree.recOn_rel, ``Datatypes.Tree.casesOn_rel,
    ``Datatypes.Tree.map_comp, ``Datatypes.Rose.recOn_rel, ``Datatypes.Rose.map_related,
    ``Accounts.OldAccount_NewAccount_Rel_domain, ``Accounts.OldAccount_NewAccount_Rel_mk_arr,
    ``Datatypes.batch_wrappedBatch_rel, ``Galois.tick_wordTick_rel,
    ``Accounts.debit_spend_rel, ``Accounts.sameSpend, ``Fold.correct, ``Fold.repaired,
    ``Unfold.original_rebuilt_rel, ``Transport.AlgConfig.elim_repair_ok, ``Transport.CoalgConfig.corec_ok,
    ``Transport.CoalgConfig.coind_ok, ``Code.fast.csimp]
  let registered := parametricExt.getState (← getEnv)
  for n in #[``Datatypes.Tree.fork_rel, ``Datatypes.Packet.data_rel, ``Datatypes.Tree.recOn_rel,
      ``Accounts.OldAccount_NewAccount_Rel_mk, ``Accounts.debit_spend_rel] do
    unless registered.any (·.declName == n) do throwError "missing bridge {n}"
  unless Compiler.hasCSimpAttribute (← getEnv) ``Code.fast.csimp do
    throwError "compiler rule missing"
  for n in targets do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
      if ax == ``Classical.choice && n != ``Datatypes.Packet.rel_split && n != ``Datatypes.projected' then
        throwError "{n} unexpectedly uses choice"
  IO.println s!"[OK] Datatype and lifting axioms checked for {targets.size} declarations"
