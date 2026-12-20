module
public import Transport.MonadRel

/-!
# Parameterized coinduction on heterogeneous relations

The order is pointwise implication. Arbitrary joins are existential
quantifiers, so the Tarski construction never selects a witness function.
We specialize generalized parameterized coinduction to the companion,
the largest compatible monotone function. This is already a closure
operator, so no extra inductive closure is needed.

In `gpaco F r g`, facts in `r` may be used immediately. Newly accumulated
facts in `g` become available only below a step of `F`.
-/

namespace Transport.Coinductive
open Parametricity
@[expose] public section
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

/-- A monotone relation transformer. -/
structure RelFn (A : Type u) (B : Type v) where
  run : Rel A B → Rel A B
  mono : ∀ {r s}, Rel.sub r s → Rel.sub (run r) (run s)

instance : CoeFun (RelFn A B) (fun _ => Rel A B → Rel A B) := ⟨RelFn.run⟩

def empty : Rel A B := fun _ _ => False
def union (r s : Rel A B) : Rel A B := fun x y => r x y ∨ s x y

def RelFn.comp (F G : RelFn A B) : RelFn A B :=
  ⟨fun r => F (G r), fun h => F.mono (G.mono h)⟩

variable {F G : RelFn A B} {r s g l : Rel A B}

def gfp (F : RelFn A B) : Rel A B :=
  fun x y => ∃ q, Rel.sub q (F q) ∧ q x y

theorem coinduct_rel (h : Rel.sub r (F r)) : Rel.sub r (gfp F) :=
  fun _ _ hr => ⟨r, h, hr⟩

theorem gfp_unfold : Rel.sub (gfp F) (F (gfp F)) :=
  fun x y ⟨_, h, p⟩ => F.mono (coinduct_rel h) x y (h x y p)

theorem gfp_fold : Rel.sub (F (gfp F)) (gfp F) :=
  coinduct_rel (F.mono gfp_unfold)

def paco (F : RelFn A B) (r : Rel A B) : Rel A B :=
  gfp ⟨fun q => F (union r q), fun h => F.mono fun x y => Or.imp_right (h x y)⟩

theorem paco_unfold : Rel.sub (paco F r) (F (union r (paco F r))) :=
  gfp_unfold (F := ⟨fun q => F (union r q), fun h => F.mono fun x y => Or.imp_right (h x y)⟩)

theorem paco_fold : Rel.sub (F (union r (paco F r))) (paco F r) :=
  gfp_fold (F := ⟨fun q => F (union r q), fun h => F.mono fun x y => Or.imp_right (h x y)⟩)

theorem paco_coind (h : Rel.sub l (F (union r l))) : Rel.sub l (paco F r) :=
  fun _ _ p => ⟨l, h, p⟩

theorem paco_mon (h : Rel.sub r s) : Rel.sub (paco F r) (paco F s) :=
  paco_coind fun x y p => F.mono (fun a b => Or.imp_left (h a b)) x y (paco_unfold x y p)

theorem paco_acc (h : ∀ q, Rel.sub r q → Rel.sub l q → Rel.sub l (paco F q)) :
    Rel.sub l (paco F r) := by
  have inc := h (union r l) (fun _ _ => Or.inl) (fun _ _ => Or.inr)
  suffices collapse : Rel.sub (paco F (union r l)) (paco F r) from
    fun x y p => collapse x y (inc x y p)
  apply paco_coind
  intro x y p
  exact F.mono (fun a b z => Or.elim z (Or.imp_right (inc a b)) Or.inr) x y (paco_unfold x y p)

def Compat (F G : RelFn A B) : Prop := ∀ r, Rel.sub (G (F r)) (F (G r))

theorem Compat.comp {H : RelFn A B} (h : Compat F G) (k : Compat F H) :
    Compat F (G.comp H) :=
  fun r x y p => h (H r) x y (G.mono (k r) x y p)

def companion (F : RelFn A B) : RelFn A B where
  run r x y := ∃ G, Compat F G ∧ G r x y
  mono h x y := fun ⟨G, k, p⟩ => ⟨G, k, G.mono h x y p⟩

theorem companion_base : Rel.sub r (companion F r) :=
  fun _ _ p => ⟨⟨id, fun h => h⟩, fun _ _ _ h => h, p⟩

theorem companion_compat : Compat F (companion F) :=
  fun r x y ⟨G, k, p⟩ => F.mono (fun _ _ h => ⟨G, k, h⟩) x y (k r x y p)

theorem companion_close (h : Compat F G) : Rel.sub (G (companion F r)) (companion F r) :=
  fun _ _ p => ⟨G.comp (companion F), h.comp companion_compat, p⟩

theorem companion_join : Rel.sub (companion F (companion F r)) (companion F r) :=
  companion_close companion_compat

/-- The guarded core takes a productive step before permitting closure. -/
def gpaco (F : RelFn A B) (r g : Rel A B) : Rel A B :=
  companion F (union r (paco (F.comp (companion F)) (union g r)))

def gupaco (F : RelFn A B) (r : Rel A B) := gpaco F r r

theorem gpaco_mon {g' : Rel A B} (hr : Rel.sub r s) (hg : Rel.sub g g') :
    Rel.sub (gpaco F r g) (gpaco F s g') :=
  (companion F).mono (fun x y => Or.imp (hr x y)
    (paco_mon (fun a b => Or.imp (hg a b) (hr a b)) x y))

theorem gpaco_base : Rel.sub r (gpaco F r g) :=
  fun x y p => companion_base x y (Or.inl p)

theorem gpaco_clo (h : Compat F G) : Rel.sub (G (gpaco F r g)) (gpaco F r g) :=
  companion_close h

private theorem core_into :
    Rel.sub (paco (F.comp (companion F)) (union g r)) (gupaco F (union g r)) :=
  fun x y p => companion_base x y (Or.inr (paco_mon (fun _ _ => Or.inl) x y p))

theorem gpaco_unfold :
    Rel.sub (gpaco F r g) (companion F (union r (F (gupaco F (union g r))))) := by
  apply (companion F).mono
  intro x y
  apply Or.imp_right
  intro p
  refine F.mono ?_ x y (paco_unfold (F := F.comp (companion F)) x y p)
  intro a b h
  exact gpaco_clo companion_compat a b ((companion F).mono
    (fun i j t => Or.elim t (gpaco_base i j) (core_into i j)) a b h)

theorem gpaco_step : Rel.sub (F (gupaco F (union g r))) (gpaco F r g) := by
  intro x y p
  apply companion_base
  right
  apply paco_fold
  exact F.mono ((companion F).mono (fun a b => Or.imp_right
    (paco_mon (fun _ _ t => Or.elim t id id) a b))) x y p

/-- Accumulate an arbitrary candidate in the guarded parameter only. -/
theorem gpaco_cofix (h : ∀ q, Rel.sub g q → Rel.sub l q → Rel.sub l (gpaco F r q)) :
    Rel.sub l (gpaco F r g) := by
  have inc := h (union g l) (fun _ _ => Or.inl) (fun _ _ => Or.inr)
  let K := F.comp (companion F)
  let p := paco K (union (union g l) r)
  have collapse : Rel.sub p (paco K (union g r)) := by
    apply paco_coind
    intro x y hp
    refine F.mono ?_ x y (paco_unfold (F := K) x y hp)
    refine fun a b t => companion_join a b ((companion F).mono ?_ a b t)
    rintro a b (((hg | hl) | hr) | hq)
    · exact companion_base a b (.inl (.inl hg))
    · exact (companion F).mono (fun _ _ => Or.imp_left Or.inr) a b (inc a b hl)
    · exact companion_base a b (.inl (.inr hr))
    · exact companion_base a b (.inr hq)
  exact fun x y t => (companion F).mono (fun a b => Or.imp_right (collapse a b)) x y (inc x y t)

/-- Soundness at empty parameters. -/
theorem gpaco_init : Rel.sub (gpaco F empty empty) (gfp F) := by
  apply coinduct_rel
  intro x y h
  refine F.mono ?_ x y (companion_compat _ x y
    ((companion F).mono (fun _ _ t => Or.elim t False.elim id) x y (gpaco_unfold x y h)))
  intro a b t
  apply gpaco_clo companion_compat a b
  exact (companion F).mono (gpaco_mon (fun _ _ z => Or.elim z id id)
    (fun _ _ z => Or.elim z id id)) a b t

/-- Flatten nested generalized proofs. In particular, the available
    parameter may itself contain entire completed subproofs. -/
theorem gpaco_gen {g' : Rel A B} (hs : Rel.sub s (gpaco F r g))
    (hg : Rel.sub g' (gupaco F (union g r))) :
    Rel.sub (gpaco F s g') (gpaco F r g) := by
  let K := F.comp (companion F)
  let b := union g r
  let p := paco K b
  let q := paco K (union g' s)
  have closed : Rel.sub (union g' s) (companion F (union b p)) := by
    rintro x y (t | t)
    · exact (companion F).mono (fun a c => Or.imp_right
        (paco_mon (fun _ _ h => Or.elim h id id) a c)) x y (hg x y t)
    · exact (companion F).mono (fun _ _ => Or.imp_left Or.inr) x y (hs x y t)
  have both : Rel.sub (union p q) p := by
    apply paco_coind
    rintro x y (t | t)
    · exact K.mono (fun _ _ => Or.imp_right Or.inl) x y (paco_unfold (F := K) x y t)
    · refine F.mono ?_ x y (paco_unfold (F := K) x y t)
      refine fun a c u => companion_join a c ((companion F).mono ?_ a c u)
      rintro a c (h | h)
      · exact (companion F).mono (fun _ _ => Or.imp_right Or.inl) a c (closed a c h)
      · exact companion_base a c (.inr (.inr h))
  intro x y t
  apply gpaco_clo companion_compat x y
  exact (companion F).mono (fun a c h => Or.elim h (hs a c)
    (fun u => companion_base a c (.inr (both a c (.inr u))))) x y t

theorem gpaco_gupaco : Rel.sub (gupaco F (gpaco F r g)) (gpaco F r g) :=
  gpaco_gen (fun _ _ h => h) (gpaco_mon (fun _ _ => Or.inr) (fun _ _ => Or.inl))

theorem gpaco_final : Rel.sub (gfp F) (gpaco F r g) := by
  intro x y h
  apply companion_base
  right
  refine paco_coind (l := gfp F) ?_ x y h
  exact fun a b p => F.mono (fun i j q => companion_base i j (.inr q)) a b (gfp_unfold a b p)

section Homogeneous
variable {H : RelFn A A}

def diagonal : RelFn A A := ⟨fun _ => Eq, fun _ _ _ p => p⟩
def converse : RelFn A A := ⟨Rel.inv, fun h x y => h y x⟩
def compose : RelFn A A :=
  ⟨fun t => Rel.comp t t, fun h x y ⟨z,p,q⟩ => ⟨z,h x z p,h z y q⟩⟩

theorem compat_diag (h : Rel.sub Eq (H Eq)) : Compat H diagonal := fun _ => h

theorem compat_inv (h : ∀ r x y, H r x y → H (Rel.inv r) y x) : Compat H converse :=
  fun r x y => h r y x

theorem compat_comp (h : ∀ r s x y z, H r x y → H s y z → H (Rel.comp r s) x z) :
    Compat H compose :=
  fun r x z ⟨y,p,q⟩ => h r r x y z p q

/-- Two-way transfer for an arbitrary labelled transition relation.
    The input can already be saturated by silent transitions. -/
def bisim (step : A → C → A → Prop) : RelFn A A where
  run t x y :=
    (∀ o x', step x o x' → ∃ y', step y o y' ∧ t x' y') ∧
    (∀ o y', step y o y' → ∃ x', step x o x' ∧ t x' y')
  mono h _ _ p := by
    constructor
    · intro o a u
      obtain ⟨b,v,t⟩ := p.1 o a u
      exact ⟨b,v,h _ _ t⟩
    · intro o b v
      obtain ⟨a,u,t⟩ := p.2 o b v
      exact ⟨a,u,h _ _ t⟩

variable (step : A → C → A → Prop)

theorem bisim_diag : Compat (bisim step) diagonal := by
  apply compat_diag
  rintro a _ rfl
  exact ⟨fun _ _ u => ⟨_,u,rfl⟩, fun _ _ u => ⟨_,u,rfl⟩⟩

theorem bisim_inv : Compat (bisim step) converse :=
  compat_inv fun _ _ _ p => ⟨p.2,p.1⟩

theorem bisim_comp : Compat (bisim step) compose := by
  apply compat_comp
  intro r s x y z p q
  constructor
  · intro o a u
    obtain ⟨b,v,t⟩ := p.1 o a u
    obtain ⟨c,w,k⟩ := q.1 o b v
    exact ⟨c,w,b,t,k⟩
  · intro o c w
    obtain ⟨b,v,k⟩ := q.2 o c w
    obtain ⟨a,u,t⟩ := p.2 o b v
    exact ⟨a,u,b,t,k⟩
end Homogeneous

/-- Close a pair of states under a pair of contexts. -/
def context (f : A → A) (k : B → B) : RelFn A B where
  run t x y := ∃ a b, t a b ∧ x = f a ∧ y = k b
  mono h _ _ := fun ⟨a,b,t,p,q⟩ => ⟨a,b,h a b t,p,q⟩

section Effects
variable {M : Type u → Type v} {N : Type u → Type w}
  {S T O P : Type u} (L : LiftRel M N) (R : Rel O P)
  (left : S → M (O × S)) (right : T → N (P × T))

/-- MonadRel states bind and pure laws. Covariance is a separate premise. -/
def LiftMono (L : LiftRel M N) : Prop :=
  ∀ {X Y : Type u} {r s : Rel X Y}, Rel.sub r s → Rel.sub (L r) (L s)

def machine (mono : LiftMono L) : RelFn S T where
  run t x y := L (ProdRel R t) (left x) (right y)
  mono h x y := mono (fun _ _ p => ⟨p.1,h _ _ p.2⟩) (left x) (right y)

/-- A context that commutes with transitions by binding a relabelling
    of observations and a recursive application to the next state. -/
theorem machine_context [Monad M] [Monad N] [MonadRel M N L] (mono : LiftMono L)
    (f : S → S) (k : T → T) (u : O → O) (v : P → P) (obs : Rel.arr R R u v)
    (hf : ∀ x, left (f x) = left x >>= fun p => pure (u p.1, f p.2))
    (hk : ∀ y, right (k y) = right y >>= fun p => pure (v p.1, k p.2)) :
    Compat (machine L R left right mono) (context f k) := by
  rintro t _ _ ⟨a,b,h,rfl,rfl⟩
  change L _ (left (f a)) (right (k b))
  rw [hf,hk]
  apply MonadRel.bind_rel (R := ProdRel R t) h
  intro x y p
  apply MonadRel.pure_rel (L := L)
  exact ⟨obs _ _ p.1,_,_,p.2,rfl,rfl⟩

theorem machine_transport (mono : LiftMono L) {t : Rel S T}
    (h : Rel.arr t (L (ProdRel R t)) left right) :
    Rel.sub t (gfp (machine L R left right mono)) :=
  coinduct_rel h

theorem optionMono : LiftMono (M := Option) (N := Option) OptionRel := by
  intro X Y r s h x y p
  cases p with
  | none => exact .none
  | some p => exact .some (h _ _ p)

abbrev Step (S O : Type u) := S → Option (O × S)
abbrev traceF (R : Rel O P) (l : Step S O) (r : Step T P) :=
  machine OptionRel R l r optionMono

/-- Every finite observation of a nonterminating run is matched. -/
def Emits (l : Step S O) (x : S) (o : O) : Nat → Prop
  | 0 => ∃ a, l x = some (o,a)
  | n+1 => ∃ p a, l x = some (p,a) ∧ Emits l a o n

theorem trace_transport {l : Step S O} {r : Step T P} {x y}
    (h : gfp (traceF R l r) x y) {o n} (e : Emits l x o n) :
    ∃ p, R o p ∧ Emits r y p n := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨a,t⟩ := e
    have k : OptionRel (ProdRel R (gfp (traceF R l r))) (l x) (r y) := gfp_unfold _ _ h
    rw [t] at k
    generalize eq : r y = b at k
    cases k with
    | some p => exact ⟨_,p.1,_,eq⟩
  | succ n ih =>
    obtain ⟨p,a,t,u⟩ := e
    have k : OptionRel (ProdRel R (gfp (traceF R l r))) (l x) (r y) := gfp_unfold _ _ h
    rw [t] at k
    generalize eq : r y = b at k
    cases k with
    | some k =>
      obtain ⟨q,v,w⟩ := ih k.2 u
      exact ⟨q,v,_,_,eq,w⟩
end Effects

def streamF (R : Rel A B) : RelFn (Nat → A) (Nat → B) where
  run t x y := R (x 0) (y 0) ∧ t (x ∘ Nat.succ) (y ∘ Nat.succ)
  mono h _ _ p := ⟨p.1,h _ _ p.2⟩

theorem stream_iff {R : Rel A B} {x y} :
    gfp (streamF R) x y ↔ ∀ i, R (x i) (y i) := by
  constructor
  · intro p i
    induction i generalizing x y with
    | zero => exact (gfp_unfold x y p).1
    | succ i ih => exact ih (gfp_unfold x y p).2
  · exact coinduct_rel (F := streamF R) (r := fun x y => ∀ i, R (x i) (y i))
      (fun _ _ h => ⟨h 0,fun i => h (i+1)⟩) x y

end

public meta section
macro "paco_step" : tactic => `(tactic| apply paco_fold _ _)
macro "gpaco_init" : tactic => `(tactic| apply gpaco_init _ _)
macro "gpaco_step" : tactic => `(tactic| apply gpaco_step _ _)
macro "gpaco_done" : tactic =>
  `(tactic| first | assumption | apply gpaco_base _ _; first | assumption | left; assumption | right; assumption)
end
end Transport.Coinductive
