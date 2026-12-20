module
public import Transport.Parametricity
public meta import Lean
import all Init.Data.Array.Basic

/-! ## Effectful binary parametricity

A lifting is indexed by the *two* monads and a relation on results. The bind law
threads an arbitrary intermediate relation, including a partial state invariant.
No decoding function, totality, or uniqueness is needed to run the simulation.
-/
namespace Transport.Parametricity
@[expose] public section
universe u v w

variable {M : Type u → Type v} {N : Type u → Type w}
  {A B C D S T E F : Type u}

abbrev LiftRel (M : Type u → Type v) (N : Type u → Type w) :=
  ∀ {A B : Type u}, Rel A B → Rel (M A) (N B)

class MonadRel (M : Type u → Type v) (N : Type u → Type w)
    [Monad M] [Monad N] (L : LiftRel M N) : Prop where
  pure_rel {A B : Type u} {R : Rel A B} {x y} : R x y → L R (pure x) (pure y)
  bind_rel {A B C D : Type u} {R : Rel A B} {Q : Rel C D}
      {x : M A} {y : N B} {f : A → M C} {g : B → N D} :
      L R x y → Rel.arr R (L Q) f g → L Q (x >>= f) (y >>= g)

attribute [parametric] MonadRel.pure_rel MonadRel.bind_rel

def IdRel (R : Rel A B) : Rel (Id A) (Id B) := R

def ReaderTRel (P : Rel S T) (L : LiftRel M N) (R : Rel A B) :
    Rel (ReaderT S M A) (ReaderT T N B) :=
  fun x y => ∀ s t, P s t → L R (x s) (y t)

def StateTRel (P : Rel S T) (L : LiftRel M N) (R : Rel A B) :
    Rel (StateT S M A) (StateT T N B) :=
  fun x y => ∀ s t, P s t → L (ProdRel R P) (x s) (y t)

def ExceptTRel (H : Rel E F) (L : LiftRel M N) (R : Rel A B) :
    Rel (ExceptT E M A) (ExceptT F N B) :=
  fun x y => L (ExceptRel H R) x.run y.run

inductive ResultRel (H : Rel E F) (P : Rel S T) (R : Rel A B) :
    EStateM.Result E S A → EStateM.Result F T B → Prop where
  | ok {a b s t} : R a b → P s t → ResultRel H P R (.ok a s) (.ok b t)
  | error {e f s t} : H e f → P s t → ResultRel H P R (.error e s) (.error f t)

def EStateMRel (H : Rel E F) (P : Rel S T) (R : Rel A B) :
    Rel (EStateM E S A) (EStateM F T B) :=
  fun x y => ∀ s t, P s t → ResultRel H P R (x s) (y t)

instance : MonadRel Id Id IdRel where
  pure_rel h := h
  bind_rel h k := k _ _ h

instance : MonadRel Option Option OptionRel where
  pure_rel h := .some h
  bind_rel h k := by cases h with
    | none => exact .none
    | some h => exact k _ _ h

instance (H : Rel E F) : MonadRel (Except E) (Except F) (ExceptRel H) where
  pure_rel h := .ok h
  bind_rel h k := by cases h with
    | error h => exact .error h
    | ok h => exact k _ _ h

instance (H : Rel E F) (P : Rel S T) :
    MonadRel (EStateM E S) (EStateM F T) (EStateMRel H P) where
  pure_rel h _ _ p := .ok h p
  bind_rel := by
    intro _ _ _ _ _ _ x y f g h k s t p
    simp only [bind, EStateM.bind]
    generalize ha : x s = a, hb : y t = b
    have r := h s t p
    rw [ha, hb] at r
    cases r with
    | ok hr hp => exact k _ _ hr _ _ hp
    | error he hp => exact .error he hp

variable [Monad M] [Monad N] {L : LiftRel M N} [MonadRel M N L]
  {R : Rel A B} {Q : Rel C D} {P : Rel S T} {H : Rel E F}

open MonadRel

instance (P : Rel S T) : MonadRel (ReaderT S M) (ReaderT T N) (ReaderTRel P L) where
  pure_rel h _ _ _ := pure_rel h
  bind_rel h k s t p := bind_rel (h s t p) (fun a b r => k a b r s t p)

instance (P : Rel S T) : MonadRel (StateT S M) (StateT T N) (StateTRel P L) where
  pure_rel h _ _ p := pure_rel (R := ProdRel _ _) ⟨h, p⟩
  bind_rel := by
    intro _ _ _ _ _ _ x y f g h k s t p
    apply bind_rel (h s t p)
    intro a b r
    exact k _ _ r.1 _ _ r.2

instance (H : Rel E F) : MonadRel (ExceptT E M) (ExceptT F N) (ExceptTRel H L) where
  pure_rel h := pure_rel (R := ExceptRel _ _) (.ok h)
  bind_rel h k := by
    apply bind_rel h
    intro a b r
    cases r with
    | ok hr => exact k _ _ hr
    | error he => exact pure_rel (R := ExceptRel _ _) (.error he)

@[parametric] theorem map_rel [LawfulMonad M] [LawfulMonad N]
    {f : A → C} {g : B → D} {x : M A} {y : N B}
    (h : L R x y) (k : Rel.arr R Q f g) : L Q (f <$> x) (g <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact bind_rel h (fun a b r => pure_rel (k a b r))

@[parametric] theorem seq_rel [LawfulMonad M] [LawfulMonad N]
    {f : M (A → C)} {g : N (B → D)} {x : Unit → M A} {y : Unit → N B}
    (h : L (Rel.arr R Q) f g) (k : Rel.arr Eq (L R) x y) :
    L Q (Seq.seq f x) (Seq.seq g y) := by
  change L Q (f <*> x ()) (g <*> y ())
  rw [seq_eq_bind_map, seq_eq_bind_map]
  exact bind_rel h fun _ _ r => map_rel (k () () rfl) r

theorem stateM_eq {x y : StateM S A} (h : StateTRel Eq IdRel Eq x y) : x = y := by
  funext s
  exact Prod.ext (h s s rfl).1 (h s s rfl).2

theorem stateM_run_eq {x y : StateM S A} (s : S) (h : StateTRel Eq IdRel Eq x y) :
    x.run s = y.run s := congrArg (fun m : StateM S A => m.run s) (stateM_eq h)

/-! State operations share a simulation law across the stack. -/
class StateOpsRel (L : LiftRel M N) (P : Rel S T) [MonadStateOf S M] [MonadStateOf T N] : Prop where
  get_rel : L P (MonadStateOf.get : M S) (MonadStateOf.get : N T)
  set_rel {s t} : P s t → L Eq (set s) (set t)
  modifyGet_rel {A B : Type u} {R : Rel A B} {f : S → A × S} {g : T → B × T} :
    Rel.arr P (ProdRel R P) f g → L R (MonadStateOf.modifyGet f) (MonadStateOf.modifyGet g)

attribute [parametric] StateOpsRel.get_rel StateOpsRel.set_rel StateOpsRel.modifyGet_rel

instance (P : Rel S T) : StateOpsRel (StateTRel P L) P where
  get_rel _ _ p := pure_rel (R := ProdRel _ _) ⟨p, p⟩
  set_rel h _ _ _ := pure_rel (R := ProdRel _ _) ⟨rfl, h⟩
  modifyGet_rel h s t p := pure_rel (h s t p)

instance (P : Rel S T) (H : Rel E F) : StateOpsRel (EStateMRel H P) P where
  get_rel _ _ p := .ok p p
  set_rel h _ _ _ := .ok rfl h
  modifyGet_rel h s t p := .ok (h s t p).1 (h s t p).2

omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem readerLift_rel {x : M A} {y : N B} (h : L R x y) :
    ReaderTRel P L R (MonadLift.monadLift x) (MonadLift.monadLift y) :=
  fun _ _ _ => h

@[parametric] theorem stateLift_rel {x : M A} {y : N B} (h : L R x y) :
    StateTRel P L R (MonadLift.monadLift x) (MonadLift.monadLift y) :=
  fun _ _ p => bind_rel h fun _ _ r => pure_rel (R := ProdRel _ _) ⟨r, p⟩

@[parametric] theorem exceptLift_rel [LawfulMonad M] [LawfulMonad N]
    {x : M A} {y : N B} (h : L R x y) :
    ExceptTRel H L R (MonadLift.monadLift x) (MonadLift.monadLift y) :=
  map_rel h (fun _ _ r => ExceptRel.ok r)

/- Automatic do-notation lifting uses the transitive class. Keep separate
heads for clients that call MonadLift directly. -/
omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem readerAutoLift_rel {x : M A} {y : N B} (h : L R x y) :
    ReaderTRel P L R (monadLift x) (monadLift y) := readerLift_rel h

@[parametric] theorem stateAutoLift_rel {x : M A} {y : N B} (h : L R x y) :
    StateTRel P L R (monadLift x) (monadLift y) := stateLift_rel h

@[parametric] theorem exceptAutoLift_rel [LawfulMonad M] [LawfulMonad N]
    {x : M A} {y : N B} (h : L R x y) :
    ExceptTRel H L R (monadLift x) (monadLift y) := exceptLift_rel h

@[parametric] theorem stateTLift_rel {x : M A} {y : N B} (h : L R x y) :
    StateTRel P L R (StateT.lift x) (StateT.lift y) := stateLift_rel h

section
variable [MonadStateOf S M] [MonadStateOf T N] [StateOpsRel L P]

instance (H : Rel E F) [LawfulMonad M] [LawfulMonad N] : StateOpsRel (ExceptTRel H L) P where
  get_rel := exceptLift_rel (StateOpsRel.get_rel (P := P))
  set_rel h := exceptLift_rel (StateOpsRel.set_rel h)
  modifyGet_rel h := exceptLift_rel (StateOpsRel.modifyGet_rel h)

instance (H : Rel E F) : StateOpsRel (ReaderTRel H L) P where
  get_rel := readerLift_rel (StateOpsRel.get_rel (P := P))
  set_rel h := readerLift_rel (StateOpsRel.set_rel h)
  modifyGet_rel h := readerLift_rel (StateOpsRel.modifyGet_rel h)

omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem get_rel : L P get get := StateOpsRel.get_rel

omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem modifyGet_rel {f : S → A × S} {g : T → B × T}
    (h : Rel.arr P (ProdRel R P) f g) : L R (modifyGet f) (modifyGet g) :=
  StateOpsRel.modifyGet_rel h

omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem modify_rel {f : S → S} {g : T → T} (h : Rel.arr P P f g) :
    L Eq (modify f) (modify g) :=
  modifyGet_rel (f := fun s => (PUnit.unit, f s)) (g := fun t => (PUnit.unit, g t))
    fun s t p => ⟨rfl, h s t p⟩
end

@[parametric] theorem readOf_rel :
    ReaderTRel P L P MonadReaderOf.read MonadReaderOf.read :=
  fun _ _ p => pure_rel p

@[parametric] theorem read_rel : ReaderTRel P L P read read := readOf_rel

class ExceptOpsRel (L : LiftRel M N) (H : Rel E F)
    [MonadExceptOf E M] [MonadExceptOf F N] : Prop where
  throw_rel {A B : Type u} {R : Rel A B} {e f} :
    H e f → L R (MonadExceptOf.throw e) (MonadExceptOf.throw f)
  catch_rel {A B : Type u} {R : Rel A B} {x y} {f : E → M A} {g : F → N B} :
    L R x y → Rel.arr H (L R) f g →
    L R (MonadExceptOf.tryCatch x f) (MonadExceptOf.tryCatch y g)

attribute [parametric] ExceptOpsRel.throw_rel ExceptOpsRel.catch_rel

instance (H : Rel E F) : ExceptOpsRel (ExceptRel H) H where
  throw_rel h := .error h
  catch_rel h k := by cases h with
    | ok r => exact .ok r
    | error r => exact k _ _ r

instance (H : Rel E F) : ExceptOpsRel (ExceptTRel H L) H where
  throw_rel h := pure_rel (R := ExceptRel _ _) (.error h)
  catch_rel h k := by
    apply bind_rel h
    intro a b r
    cases r with
    | ok hr => exact pure_rel (R := ExceptRel _ _) (.ok hr)
    | error he => exact k _ _ he

instance (H : Rel E F) (P : Rel S T) : ExceptOpsRel (EStateMRel H P) H where
  throw_rel h _ _ p := .error h p
  catch_rel := by
    intro _ _ _ x y f g h k s t p
    simp only [MonadExceptOf.tryCatch, EStateM.tryCatch]
    generalize ha : x s = a, hb : y t = b
    have r := h s t p
    rw [ha, hb] at r
    cases r with
    | ok hr hp => exact .ok hr hp
    | error he hp => exact k _ _ he _ _ hp

section
variable [MonadExceptOf E M] [MonadExceptOf F N] [ExceptOpsRel L H]

instance (P : Rel S T) : ExceptOpsRel (StateTRel P L) H where
  throw_rel h := stateLift_rel (ExceptOpsRel.throw_rel h)
  catch_rel h k s t p := ExceptOpsRel.catch_rel (h s t p) fun _ _ r => k _ _ r s t p

omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem throw_rel {e f} (h : H e f) : L R (throw e) (throw f) :=
  ExceptOpsRel.throw_rel h

omit [Monad M] [Monad N] [MonadRel M N L] in
@[parametric] theorem catch_rel {x y} {f : E → M A} {g : F → N B}
    (h : L R x y) (k : Rel.arr H (L R) f g) : L R (tryCatch x f) (tryCatch y g) :=
  ExceptOpsRel.catch_rel h k
end

@[parametric] theorem ite_rel {X : Type v} {Y : Type w} {G : Rel X Y}
    {p q : Prop} [Decidable p] [Decidable q] {x x' y y'}
    (hp : p ↔ q) (ht : p → G x y) (hf : ¬p → G x' y') :
    G (if p then x else x') (if q then y else y') := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (hp.mp h)]; exact ht h
  · rw [ite_eq_right h, ite_eq_right (mt hp.mpr h)]; exact hf h

@[parametric] theorem dite_rel {X : Type v} {Y : Type w} {G : Rel X Y}
    {p q : Prop} [Decidable p] [Decidable q] {x : p → X} {x' : ¬p → X}
    {y : q → Y} {y' : ¬q → Y} (hp : p ↔ q)
    (ht : ∀ h k, G (x h) (y k)) (hf : ∀ h k, G (x' h) (y' k)) :
    G (dite p x x') (dite q y y') := by
  by_cases h : p
  · rw [dite_eq_left h, dite_eq_left (hp.mp h)]; exact ht h _
  · rw [dite_eq_right h, dite_eq_right (mt hp.mpr h)]; exact hf h _

/-! The accumulator relation is the loop invariant. A break must match a break. -/
inductive ForInStepRel (R : Rel A B) : Rel (ForInStep A) (ForInStep B) where
  | done {x y} : R x y → ForInStepRel R (.done x) (.done y)
  | yield {x y} : R x y → ForInStepRel R (.yield x) (.yield y)

attribute [parametric] ForInStepRel.done ForInStepRel.yield

universe i
variable {A₀ B₀ : Type i} {R₀ : Rel A₀ B₀}
def ListArrayRel (R₀ : Rel A₀ B₀) : Rel (List A₀) (Array B₀) :=
  fun xs ys => ListRel R₀ xs ys.toList

@[parametric] theorem list_forIn_rel :
    Rel.arr (ListRel R₀) (Rel.arr Q (Rel.arr
      (Rel.arr R₀ (Rel.arr Q (L (ForInStepRel Q)))) (L Q)))
      (@ForIn.forIn M (List A₀) A₀ inferInstance C)
      (@ForIn.forIn N (List B₀) B₀ inferInstance D) := by
  intro xs ys h i j hij f g k
  induction h generalizing i j with
  | nil =>
    rw [List.forIn_nil, List.forIn_nil]
    exact pure_rel hij
  | cons hab _ ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply bind_rel (k _ _ hab _ _ hij)
    intro a b r
    cases r with
    | done h => exact pure_rel h
    | yield h => exact ih _ _ h

/- The standard conversion theorem uses arithmetic automation with a classical
dependency on some Lean versions. Count down the remaining array suffix instead. -/
private theorem array_suffix (xs : Array A₀) (f : A₀ → C → M (ForInStep C))
    (i : Nat) (h : i ≤ xs.size) (b : C) :
    Array.forIn'.loop xs (fun a _ => f a) i h b =
      forIn (xs.toList.drop (xs.size - i)) b f := by
  induction i generalizing b with
  | zero =>
    rw [Nat.sub_zero, ← Array.length_toList, List.drop_length, List.forIn_nil]
    rfl
  | succ i ih =>
    have hi : xs.size - (i + 1) < xs.toList.length := Nat.sub_lt
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h) (Nat.zero_lt_succ _)
    have hpos : 1 ≤ xs.size - i := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h)
    have next : xs.size - (i + 1) + 1 = xs.size - i := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel hpos]
    rw [List.drop_eq_getElem_cons hi, next, Array.getElem_toList, List.forIn_cons]
    simp only [Array.forIn'.loop, ih, Nat.sub_add_eq, Nat.sub_right_comm]
    rfl

private theorem array_as_list (xs : Array A₀) (b : C) (f : A₀ → C → M (ForInStep C)) :
    forIn xs b f = forIn xs.toList b f := by
  change Array.forIn'.loop xs (fun a _ => f a) xs.size (Nat.le_refl _) b = _
  rw [array_suffix, Nat.sub_self, List.drop_zero]

@[parametric] theorem list_array_forIn_rel :
    Rel.arr (ListArrayRel R₀) (Rel.arr Q (Rel.arr
      (Rel.arr R₀ (Rel.arr Q (L (ForInStepRel Q)))) (L Q)))
      (@ForIn.forIn M (List A₀) A₀ inferInstance C)
      (@ForIn.forIn N (Array B₀) B₀ inferInstance D) := by
  intro xs ys h i j hij f g k
  rw [array_as_list]
  exact list_forIn_rel xs ys.toList h i j hij f g k

def ArrayListRel (R₀ : Rel A₀ B₀) : Rel (Array A₀) (List B₀) :=
  fun xs ys => ListRel R₀ xs.toList ys

@[parametric] theorem array_list_forIn_rel :
    Rel.arr (ArrayListRel R₀) (Rel.arr Q (Rel.arr
      (Rel.arr R₀ (Rel.arr Q (L (ForInStepRel Q)))) (L Q)))
      (@ForIn.forIn M (Array A₀) A₀ inferInstance C)
      (@ForIn.forIn N (List B₀) B₀ inferInstance D) := by
  intro xs ys h i j hij f g k
  rw [array_as_list]
  exact list_forIn_rel xs.toList ys h i j hij f g k

@[parametric] theorem array_forIn_rel :
    Rel.arr (ArrayRel R₀) (Rel.arr Q (Rel.arr
      (Rel.arr R₀ (Rel.arr Q (L (ForInStepRel Q)))) (L Q)))
      (@ForIn.forIn M (Array A₀) A₀ inferInstance C)
      (@ForIn.forIn N (Array B₀) B₀ inferInstance D) := by
  intro xs ys h i j hij f g k
  rw [array_as_list]
  exact list_array_forIn_rel xs.toList ys h i j hij f g k

theorem listRel_refl (xs : List A₀) : ListRel Eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

/- Lean 4.37's stock range iterator itself depends on choice through
well-founded recursion. Keep the relational proof parametric in the iterator
and provide a scoped structural implementation for constructive clients. -/
namespace StructuralRange

def loop (f : Nat → C → M (ForInStep C)) (step : Nat) : Nat → Nat → C → M C
  | 0, _, b => pure b
  | n + 1, i, b => do
    match ← f i b with
    | .done c => pure c
    | .yield c => loop f step n (i + step) c

scoped instance (priority := high) : ForIn M Std.Legacy.Range Nat where
  forIn r b f := loop f r.step r.size r.start b

theorem loop_eq (f : Nat → C → M (ForInStep C)) (step n i : Nat) (b : C) :
    loop f step n i b = forIn (List.range' i n step) b f := by
  induction n generalizing i b with
  | zero => rw [loop, List.range'_zero, List.forIn_nil]
  | succ n ih =>
    rw [loop, List.range'_succ, List.forIn_cons]
    apply congrArg (Bind.bind (f i b))
    funext s
    cases s with
    | done => rfl
    | yield => exact ih _ _

end StructuralRange

def RangeLaw (M : Type u → Type v) [Monad M] [ForIn M Std.Legacy.Range Nat] (C : Type u) : Prop :=
  ∀ (r : Std.Legacy.Range) (b : C) (f : Nat → C → M (ForInStep C)),
    forIn r b f = forIn (List.range' r.start r.size r.step) b f

open scoped StructuralRange in
theorem structural_range_law : RangeLaw M C :=
  fun r b f => StructuralRange.loop_eq f r.step r.size r.start b

@[parametric] theorem range_forIn_rel [ForIn M Std.Legacy.Range Nat] [ForIn N Std.Legacy.Range Nat]
    (left : RangeLaw M C) (right : RangeLaw N D) :
    Rel.arr Eq (Rel.arr Q (Rel.arr
      (Rel.arr Eq (Rel.arr Q (L (ForInStepRel Q)))) (L Q)))
      (@ForIn.forIn M Std.Legacy.Range Nat inferInstance C)
      (@ForIn.forIn N Std.Legacy.Range Nat inferInstance D) := by
  intro xs ys h i j hij f g k
  subst ys
  rw [left xs i f, right xs j g]
  exact list_forIn_rel _ _ (listRel_refl _) i j hij f g k

@[parametric] theorem listArray_nil : ListArrayRel R [] (Array.emptyWithCapacity 0) := .nil

@[parametric] theorem listArray_cons :
    Rel.arr R (Rel.arr (ListArrayRel R) (ListArrayRel R))
      List.cons (fun x xs => (Array.emptyWithCapacity 1).push x ++ xs) := by
  intro x y h xs ys hs
  unfold ListArrayRel
  rw [Array.toList_append]
  exact .cons h hs

@[parametric] theorem listArray_append :
    Rel.arr (ListArrayRel R) (Rel.arr (ListArrayRel R) (ListArrayRel R))
      HAppend.hAppend HAppend.hAppend := by
  intro xs ys h us vs k
  unfold ListArrayRel
  rw [Array.toList_append]
  exact list_append_rel _ _ h _ _ k

@[parametric] theorem listArray_map :
    Rel.arr (Rel.arr R Q) (Rel.arr (ListArrayRel R) (ListArrayRel Q))
      List.map Array.map := by
  intro f g h xs ys k
  unfold ListArrayRel
  rw [Array.toList_map]
  exact list_map_rel _ _ h _ _ k

@[parametric] theorem listArray_length :
    Rel.arr (ListArrayRel R) Eq List.length Array.size := by
  intro xs ys h
  rw [← Array.length_toList]
  exact list_length_rel _ _ h

end

public meta section
open Lean Meta Elab

namespace Refinement
initialize registerTraceClass `Transport.refinement
initialize unfoldAttr : TagAttribute ←
  registerTagAttribute `transport_unfold "Expand this helper before matching refinement rules"

structure Rule where
  name : Name
  head : Name
  priority : Nat
  deriving Inhabited, BEq

initialize rules : SimpleScopedEnvExtension Rule (Array Rule) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun rs r => (rs.filter (·.name != r.name)).push r
  }

syntax (name := autoref_rule) "autoref_rule" (num)? : attr

initialize registerBuiltinAttribute {
  name := `autoref_rule
  descr := "Try this refinement theorem before parametric bridges, highest priority first"
  add := fun name stx kind => do
    let priority := if stx[1].isNone then 100 else stx[1][0].isNatLit?.getD 100
    let mut t := (← getConstInfo name).type
    while t.isForall do t := t.bindingBody!
    unless t.getAppNumArgs ≥ 2 do throwError "expected a relational conclusion"
    let some head := t.appFn!.appArg!.getAppFn.constName?
      | throwError "expected a rigid operation on the left of a refinement rule"
    rules.add { name, head, priority } kind
}

/-- `id_op` is a meta-level tag. Only a rigid head can trigger backchaining.
Beta/zeta reduction exposes the operation without unfolding bind or instances. -/
structure Op where
  term : Expr
  head : Option Name
  deriving Inhabited

partial def tag (e : Expr) : MetaM Op := do
  let e := e.cleanupAnnotations.headBeta
  if e.isLet then return ← tag (e.letBody!.instantiate1 e.letValue!)
  if e.isMData then return ← tag e.mdataExpr!
  if e.isAppOf ``liftM then
    if let some e' ← unfoldDefinition? e then return ← tag e'
  let head := e.getAppFn.constName?
  if let some n := head then
    if unfoldAttr.hasTag (← getEnv) n then
      if let some e' ← unfoldDefinition? e then return ← tag e'
  return ⟨e, head⟩

structure Pair where
  a : Expr
  b : Expr
  h : Expr
  r : Expr

structure Config where
  hints : Array Expr := #[]
  ctx : Array Pair := #[]
  generate : Bool := false
  partialProof : Bool := false
  fuel : Nat := 128

/-- Collect representation relations, including the ones hidden under a
transformer's implicit result-type lambdas. -/
partial def hintsOf (r : Expr) : Array Expr := Id.run do
  let mut r := r
  while r.isLambda do r := r.bindingBody!
  let args := r.getAppArgs
  if r.isAppOfArity ``Rel.arr 6 then return hintsOf args[4]! ++ hintsOf args[5]!
  if [``StateTRel, ``ReaderTRel, ``ExceptTRel, ``EStateMRel].any r.isAppOf then
    return hintsOf args[6]! ++ hintsOf args[7]!
  if r.isAppOf ``IdRel then return #[]
  if r.hasLooseBVars || r.isAppOf ``Eq then return #[]
  return #[r]

def endpoints? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  let t ← whnf (← inferType r)
  unless t.isForall do return none
  let u := t.bindingBody!
  if u.isForall && !u.bindingDomain!.hasLooseBVars && u.bindingBody! == mkSort .zero then
    return some (t.bindingDomain!, u.bindingDomain!)
  return none

private def unify (a b : Expr) : MetaM Unit := do
  unless ← isDefEq a b do throwError "expected {b}, got {a}"

/-- Resolve a relation hole only from known input types. Assign the target
carrier at the same time. A free result is homogeneous by default. -/
private def inferRel (cfg : Config) (mv : Expr) : MetaM Unit := do
  unless mv.isMVar do return
  let some (a,b) ← endpoints? mv | return
  let a ← instantiateMVars a
  if a.hasExprMVar then return
  for r in cfg.hints do
    if r.hasExprMVar then continue
    let some (x,y) ← endpoints? r | continue
    if ← withoutModifyingState do return (← isDefEq a x) && (← isDefEq b y) then
      unify mv r
      return
  if ← isDefEq a b then unify mv (← mkAppOptM ``Eq #[a])

/-- Reconstruct the rank-2 lifting from its application to a result relation.
This pins down L before comparing `L R x y` with a goal containing holes. -/
private def lifting? (r : Expr) : MetaM (Option Expr) := do
  let some n := r.getAppFn.constName? | return none
  unless [``StateTRel, ``ReaderTRel, ``ExceptTRel, ``EStateMRel, ``IdRel, ``OptionRel,
      ``ExceptRel].contains n do return none
  let args := r.appFn!.getAppArgs
  let i := if [``StateTRel, ``ReaderTRel, ``ExceptTRel, ``ExceptRel].contains n then 2 else 0
  let u ← inferType args[i]!
  withLocalDecl `α .implicit u fun a => withLocalDecl `β .implicit u fun b => do
    let body := mkAppN r.getAppFn ((args.set! i a).set! (i+1) b)
    return some (← mkLambdaFVars #[a,b] body)

private def peel (name : Name) : MetaM (Expr × Expr × Array Expr) := do
  let c ← mkConstWithFreshMVarLevels name
  let (xs, _, ty) ← forallMetaTelescope (← inferType c)
  let mut t := ty
  let mut args := xs
  while t.isAppOfArity ``Rel.arr 8 do
    let p := t.getAppArgs
    let a ← mkFreshExprMVar p[0]!
    let b ← mkFreshExprMVar p[1]!
    let h ← mkFreshExprMVar (mkApp2 p[4]! a b)
    t := mkApp2 p[5]! (mkApp p[6]! a).headBeta (mkApp p[7]! b).headBeta
    args := args ++ #[a,b,h]
  return (mkAppN c args, t, args)

private def alternatives (head : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let rs := (rules.getState env).filter (·.head == head)
  let mut ns := (rs.qsort fun a b => a.priority > b.priority).map (·.name)
  for e in parametricExt.getState env ++ builtinParametricDecls do
    if e.absHead? == some head && !ns.contains e.declName then ns := ns.push e.declName
  return ns

private def closeLeaf (cfg : Config) (target : Expr) : TermElabM Expr := do
  let target ← instantiateMVars target
  if target.hasExprMVar then throwError "ambiguous refinement {target}"
  let g ← mkFreshExprSyntheticOpaqueMVar target
  let saved ← Term.saveState
  try
    let tac ← `(tactic| first | assumption | rfl | (simp only [*, Nat.two_mul, Nat.mul_two] <;> done) | (simp_all <;> done) | omega | grind)
    let [] ← Tactic.run g.mvarId! (Tactic.withoutRecover <| Tactic.evalTactic tac)
      | throwError "unsolved leaf"
    return ← instantiateMVars g
  catch _ => saved.restore
  if cfg.partialProof then return g
  throwError "unproved refinement leaf {target}"

private def replaceInputs (cfg : Config) (e : Expr) : Expr :=
  e.replaceFVars (cfg.ctx.map (·.a)) (cfg.ctx.map (·.b))

private def checkedReplace (cfg : Config) (e : Expr) : MetaM Expr := do
  let t := replaceInputs cfg e
  check t
  return t

/-- A rule is attempted transactionally. The left operation and lifting are
rigid before the right endpoint is assigned. Arrows synthesize their bodies
in a paired local context and abstract only the concrete variable. -/
partial def solve (cfg : Config) (target : Expr) : TermElabM Expr := do
  let t ← instantiateMVars target
  if cfg.fuel == 0 then throwError "refinement depth limit at {t}"
  let cfg := { cfg with fuel := cfg.fuel - 1 }
  trace[Transport.refinement] "goal {t}"
  if t.isAppOfArity ``RangeLaw 4 then
    let args := t.getAppArgs
    for rule in [``structural_range_law, ``Std.Legacy.Range.forIn_eq_forIn_range'] do
      let c ← mkConstWithFreshMVarLevels rule
      let proof := mkApp3 c args[0]! args[3]! args[1]!
      if ← isDefEq (← inferType proof) t then return proof
    return ← closeLeaf cfg t
  if t.isForall then
    return ← withLocalDeclD t.bindingName! t.bindingDomain! fun h => do
      mkLambdaFVars #[h] (← solve cfg (t.bindingBody!.instantiate1 h))
  if t.getAppNumArgs < 2 then return ← closeLeaf cfg t
  let r := t.appFn!.appFn!
  let lhs ← tag t.appFn!.appArg!
  let rhs ← tag t.appArg!
  let a := lhs.term
  let b := rhs.term
  if cfg.generate && b.isApp && b.appFn!.isMVar && b.appArg!.isFVar then
    -- In a dite branch the target function takes the concrete guard proof.
    let out ← mkFreshExprMVar (← inferType b)
    let pr ← solve cfg (mkApp2 r a out)
    unify b.appFn! (← mkLambdaFVars #[b.appArg!] (← instantiateMVars out))
    return pr
  if r.isAppOfArity ``Rel.arr 6 then
    let args := r.getAppArgs
    let d := args[4]!
    let c := args[5]!
    return ← withLocalDeclD `a args[0]! fun x =>
      withLocalDeclD `b args[1]! fun y =>
        withLocalDeclD `hab (mkApp2 d x y) fun h => do
          let ctx := cfg.ctx.push ⟨x,y,h,d⟩
          let out ← if b.isMVar then mkFreshExprMVar args[3]! else pure (mkApp b y).headBeta
          let arg := (mkApp a x).headBeta
          let mut pr ← solve {cfg with ctx} (mkApp2 c arg out)
          if b.isMVar then
            let mut value ← instantiateMVars out
            -- A rule such as `f x = fast x` shares an input on both sides.
            -- Rewrite that occurrence along the binder equality before closing.
            if value.containsFVar x.fvarId! && d.isAppOf ``Eq then
              let step ← mkCongrArg (← mkLambdaFVars #[x] value) h
              pr ← mkEqMP (← mkCongrArg (mkApp c arg) step) pr
              value := value.replaceFVar x y
            let fn ← mkLambdaFVars #[y] value
            unify b fn.eta
          mkLambdaFVars #[x,y,h] (← instantiateMVars pr)
  for p in cfg.ctx.reverse do
    if a == p.a then
      if ← isDefEq p.r r then
        if ← isDefEq b p.b then return p.h
  if r.isAppOf ``Eq && !b.hasExprMVar then
    if ← isDefEq a b then return ← mkEqRefl a
  if let some head := lhs.head then
    let names ← alternatives head
    for n in names do
      let s ← Term.saveState
      try
        let (proof, concl, args) ← peel n
        let ra := concl.appFn!.appFn!
        let l := concl.appFn!.appArg!
        unless l.getAppFn.isConstOf head do throwError "unmatched operation"
        unify l a
        if ra.getAppFn.isMVar && ra.getAppNumArgs == 3 then
          if let some lift ← lifting? r then unify ra.getAppFn lift
        unify ra r
        unify concl.appArg! b
        -- Decide a translated guard before synthesizing its Decidable instance.
        if cfg.generate && (head == ``ite || head == ``dite) then
          unify concl.appArg!.getAppArgs[1]! (← checkedReplace cfg a.getAppArgs[1]!)
        -- First fill relation parameters and their output carriers. Then
        -- resolve instance arguments (also implicit class projection fields).
        for mv in args do
          if ← mv.mvarId!.isAssigned then continue
          let mt ← instantiateMVars (← inferType mv)
          if mt.isAppOf ``Rel then inferRel cfg mv
        for mv in args do
          if ← mv.mvarId!.isAssigned then continue
          let mt ← instantiateMVars (← inferType mv)
          if (← isClass? mt).isSome then unify mv (← synthInstance mt)
        for mv in args do
          if ← mv.mvarId!.isAssigned then continue
          let mt ← instantiateMVars (← inferType mv)
          if ← isProp mt then
            let pr ← solve cfg mt
            unify mv pr
        let res ← instantiateMVars proof
        for mv in args do
          unless ← mv.mvarId!.isAssigned do throwError "unresolved argument {mv} of {n}"
        trace[Transport.refinement] "used {n}"
        return res
      catch e =>
        s.restore
        trace[Transport.refinement] "rejected {n}: {e.toMessageData}"
    if names.isEmpty && r.isAppOf ``IdRel && !(← inferType a).isAppOf ``Id then
      return ← solve cfg (mkApp2 r.appArg! a b)
    if !cfg.generate && names.isEmpty && (← lifting? r).isSome then
      if let some a' ← unfoldDefinition? a then
        let b' := (← unfoldDefinition? b).getD b
        return ← solve cfg (mkApp2 r a' b')
  if cfg.generate && b.isMVar && r.isAppOf ``Eq then unify b (← checkedReplace cfg a)
  let target ← instantiateMVars (mkApp2 r a b)
  if !b.hasExprMVar && r.isAppOf ``ListRel && r.appArg!.isAppOf ``Eq then
    if ← isDefEq a b then return ← mkAppM ``listRel_refl #[a]
  closeLeaf cfg target

end Refinement

open Refinement Tactic

/-- Relate two do-blocks. Optional relations select intermediate invariants.
A StateM equality is reduced to a two-run simulation with equality on states. -/
elab "monad_rel" hs:("[" term,* "]")? : tactic => withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.intros
  goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    let mut hints := #[]
    if let some h := hs then
      for stx in h.raw[1].getSepArgs do
        let r ← Term.elabTerm stx none
        Term.synthesizeSyntheticMVarsNoPostponing
        hints := hints.push (← instantiateMVars r)
    let mut g := goal
    if t.isAppOf ``Eq then
      if t.appFn!.appArg! == t.appArg! then
        goal.refl
        replaceMainGoal []
        return
      let lemma := if t.appFn!.appArg!.isAppOf ``StateT.run then ``stateM_run_eq else ``stateM_eq
      let saved ← saveState
      if let some [g'] ← observing? (goal.apply (← mkConstWithFreshMVarLevels lemma)) then
        g := g'
      else saved.restore
    let target ← instantiateMVars (← g.getType)
    if target.getAppNumArgs ≥ 2 then hints := hints ++ hintsOf target.appFn!.appFn!
    let p ← solve { hints, partialProof := true } target
    let p ← instantiateMVars p
    check p
    unless ← isDefEq (← inferType p) target do throwError "monad_rel: unexpected proof type"
    g.assign p
    replaceMainGoal (← getMVarsNoDelayed p).toList

end
end Transport.Parametricity
