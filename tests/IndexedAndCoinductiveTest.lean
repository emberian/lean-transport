import Transport
open Transport.Parametricity Transport.Coinductive
namespace IndexedTest

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n} : α → Vec α n → Vec α (n+1)

#derive_indexed_rel Vec

inductive Ty where
  | num | flag

inductive Term : List Ty → Ty → Type where
  | top {Γ t} : Term (t :: Γ) t
  | weak {Γ t u} : Term Γ t → Term (u :: Γ) t
  | lit {Γ} : Nat → Term Γ .num
  | plus {Γ} : Term Γ .num → Term Γ .num → Term Γ .num
  | cond {Γ t} : Term Γ .flag → Term Γ t → Term Γ t → Term Γ t

#derive_indexed_rel Term

inductive HasType (A : Type u) : List A → A → Ty → Prop where
  | hd {x Γ} : HasType A (x::Γ) x .num
  | tl {x y Γ t} : HasType A Γ x t → HasType A (y::Γ) x t
#derive_indexed_rel HasType

inductive Step (S : Type u) (next : S → S) : S → S → Prop where
  | go (x) : Step S next x (next x)
  | twice {x y z} : Step S next x y → Step S next y z → Step S next x z
#derive_indexed_rel Step

inductive Table (A : Type u) : Nat → Type u where
  | mk (n : Nat) : (Fin n → A) → Table A n

#derive_indexed_rel Table

example (f : Fin 3 → Nat) :
    Table.Rel (Rel.graph Nat.succ) Eq (.mk 3 f) (.mk 3 (Nat.succ ∘ f)) :=
  Table.mk_rel rfl ⟨rfl, fun _ _ e => by cases eq_of_heq e; rfl⟩ rfl

inductive At (A : Type u) : (n : Nat) → Fin n → Type u
  | head {n} : A → At A (n+1) 0
  | next {n} {i : Fin n} : At A n i → At A (n+1) i.succ
#derive_indexed_rel At

example {Boxed : Type} {R : Rel Nat Boxed} {n : Nat} {i : Fin n} {a : At Nat n i} {b : At Boxed n i}
    (h : At.Rel R Eq Eq a b) : At.Rel R Eq Eq (.next a) (.next b) :=
  At.next_rel rfl (HEq.refl _) h rfl rfl

section Vectors
variable {A : Type u} {B : Type v} {C : Type w} {R : Rel A B} {S : Rel B C}

example (a : A) (b : B) (h : R a b) :
    Vec.Rel R Eq (.cons a .nil) (.cons b .nil) := by zip

example {m n} {v : Vec A m} {w : Vec B n} {I : Rel Nat Nat}
    (h : Vec.Rel R I v w) : I m n := Vec.rel_index h

example {m n} {v : Vec A m} {w : Vec B n} (h : Vec.Rel R Eq v w) :
    Vec.Rel R.inv (Rel.inv Eq) w v := Vec.rel_inv h

example {n} {x : Vec A n} {z : Vec C n} (h : Vec.Rel (R.comp S) Eq x z) :
    ∃ y : Vec B n, Vec.Rel R Eq x y ∧ Vec.Rel S Eq y z :=
  Vec.rel_split R S h

example {n} : (fun x y : Vec A n => Vec.Rel Eq Eq x y) = Eq := Vec.rel_eq
end Vectors

structure Box where
  val : Nat

abbrev boxRel := Rel.cograph Box.val

instance : RightUnique boxRel where
  rightUnique := by
    rintro n ⟨a⟩ ⟨b⟩ h k
    exact congrArg Box.mk (Eq.trans (Eq.symm h) k)

abbrev Value (V : Type) : Ty → Type
  | .num => V
  | .flag => Bool

def Env (V : Type) : List Ty → Type
  | [] => Unit
  | t :: Γ => Value V t × Env V Γ

def unbox : (t : Ty) → Value Box t → Value Nat t
  | .num => Box.val
  | .flag => id

def decode : (Γ : List Ty) → Env Box Γ → Env Nat Γ
  | [], _ => ()
  | t :: Γ, ρ => (unbox t ρ.1, decode Γ ρ.2)

def eval {V : Type} (lit : Nat → V) (add : V → V → V) :
    {Γ : List Ty} → {t : Ty} → Term Γ t → Env V Γ → Value V t
  | _, _, .top, ρ => ρ.1
  | _, _, .weak e, ρ => eval lit add e ρ.2
  | _, _, .lit n, _ => lit n
  | _, _, .plus a b, ρ => add (eval lit add a ρ) (eval lit add b ρ)
  | _, _, .cond c a b, ρ => bif eval lit add c ρ then eval lit add a ρ else eval lit add b ρ

def addBox (x y : Box) : Box := ⟨x.val + y.val⟩

theorem evalDecode {Γ t} (e : Term Γ t) (ρ : Env Box Γ) :
    unbox t (eval Box.mk addBox e ρ) = eval id Nat.add e (decode Γ ρ) := by
  induction e with
  | top | lit => rfl
  | weak _ ih => exact ih ρ.2
  | plus a b ia ib =>
    exact congr (congrArg Nat.add (ia ρ)) (ib ρ)
  | cond c a b ic ia ib =>
    have h : eval Box.mk addBox c ρ = eval id Nat.add c (decode _ ρ) := ic ρ
    simp only [eval, h]
    cases (eval id Nat.add c (decode _ ρ) : Bool)
    · exact ib ρ
    · exact ia ρ

abbrev envRel (Γ : List Ty) := Rel.cograph (decode Γ)

def termRel (Γ : List Ty) : Rel (Term Γ .num) (Term Γ .num) := Term.Rel Eq Eq

instance (Γ : List Ty) : RightTotal (termRel Γ) := ⟨fun e => ⟨e,Term.rel_diag⟩⟩

@[parametric] theorem evalBridge {Γ} :
    Rel.arr (termRel Γ) (Rel.arr (envRel Γ) boxRel)
      (@eval Nat id Nat.add Γ .num) (@eval Box Box.mk addBox Γ .num) := by
  intro x y h
  cases eq_of_heq (Term.rel_heq h)
  rintro _ ρ rfl
  exact (evalDecode x ρ).symm

theorem evalTransfer (Γ : List Ty) : ∀ (e : Term Γ .num) (ρ : Env Box Γ),
    eval Box.mk addBox (.plus e (.lit 2)) ρ =
    eval Box.mk addBox (.plus (.lit 2) e) ρ := by
  transfer [envRel Γ, termRel Γ]
  guard_target = ∀ (e : Term Γ .num) (ρ : Env Nat Γ),
    eval id Nat.add (.plus e (.lit 2)) ρ = eval id Nat.add (.plus (.lit 2) e) ρ
  intro e ρ
  exact Nat.add_comm _ _

section Judgments
variable {A : Type u} {B : Type v} {R : Rel A B}

instance typingRules [RightUnique R] : HasType.Rules (ListRel R) R Eq (HasType B) where
  hd _ _ _ _ cs p := by
    cases cs with
    | cons r _ =>
      cases RightUnique.rightUnique r p
      exact ⟨_,.hd,rfl⟩
  tl _ _ _ _ _ ih _ _ cs p := by
    cases cs with
    | cons _ rs =>
      obtain ⟨_,t,e⟩ := ih _ _ rs p
      exact ⟨_,.tl t,e⟩

theorem typingTransport [RightUnique R] {Γ Δ x y t} (c : ListRel R Γ Δ) (p : R x y)
    (h : HasType A Γ x t) : HasType B Δ y t :=
  HasType.rel_forward (ListRel R) R Eq (HasType B) c p rfl h

theorem typingIff [BiUnique R] {Γ Δ x y t} (c : ListRel R Γ Δ) (p : R x y) :
    HasType A Γ x t ↔ HasType B Δ y t := by
  have flip : Rel.inv (ListRel R) = ListRel R.inv :=
    Transport.BNF.extRel (fun a b h => Transport.BNF.ListLaws.rel_flip R R.inv
      (fun _ _ e => e) b a h) (fun a b h => Transport.BNF.ListLaws.rel_flip R.inv R
      (fun _ _ e => e) a b h)
  have invEq : Rel.inv (@Eq Ty) = Eq := funext fun _ => funext fun _ => propext eq_comm
  letI : HasType.Rules (Rel.inv (ListRel R)) R.inv (Rel.inv Eq) (HasType A) := by
    rw [flip,invEq]
    infer_instance
  exact HasType.rel_iff (R2 := Eq) c p rfl

theorem stepSimulation {f : A → A} {g : B → B} (next : Rel.arr R R f g)
    {x y x'} (p : R x y) (h : Step A f x x') : ∃ y', Step B g y y' ∧ R x' y' := by
  letI : Step.Rules (A1 := f) R R (Step B g) := {
    go := fun _ _ h => ⟨_,.go _,next _ _ h⟩
    twice := by
      intro _ _ _ _ _ ih jh b rel
      obtain ⟨_,i,s⟩ := ih b rel
      obtain ⟨_,j,t⟩ := jh _ s
      exact ⟨_,.twice i j,t⟩ }
  exact Step.rel_sim R R (Step B g) h y p
end Judgments

namespace Infinite

def leftStream (n i : Nat) := n + i
def rightStream (n i : Nat) := i + n

theorem streamEquiv (n : Nat) : gfp (streamF Eq) (leftStream n) (rightStream n) := by
  gpaco_init
  let shift : Rel (Nat → Nat) (Nat → Nat) :=
    fun x y => ∃ k, x = leftStream k ∧ y = rightStream k
  refine gpaco_cofix (l := shift) ?_ _ _ ⟨n,rfl,rfl⟩
  rintro g _ ih _ _ ⟨k,rfl,rfl⟩
  gpaco_step
  constructor
  · exact Nat.add_comm k 0
  · have t : g (leftStream k ∘ Nat.succ) (rightStream k ∘ Nat.succ) := by
      apply ih
      refine ⟨k+1,?_,?_⟩
      · funext i
        exact (Nat.add_succ k i).trans (Nat.succ_add k i).symm
      · funext i
        exact (Nat.succ_add i k).trans (Nat.add_succ i k).symm
    gpaco_done

theorem streamPac (x : Nat → Nat) : paco (streamF Eq) empty x x := by
  refine paco_acc (l := Eq) ?_ _ _ rfl
  rintro g _ ih a _ rfl
  paco_step
  exact ⟨rfl,.inl (ih _ _ rfl)⟩

def inc (s : Box) : Box := ⟨s.val + 1⟩
def count : Transport.Coinductive.Step Nat Nat := fun n => some (n,n+1)
def tick : Transport.Coinductive.Step Box Nat := fun s => some (s.val,inc s)

theorem tickContext : Compat (traceF Eq count tick) (context Nat.succ inc) :=
  machine_context OptionRel Eq count tick optionMono Nat.succ inc Nat.succ Nat.succ
    (by rintro _ _ rfl; rfl) (fun _ => rfl) (fun _ => rfl)

/-- Only the initial pair is in the candidate. The successor pair is
    justified by the compatible context, then the guarded hypothesis. -/
theorem divergingSimulation : gfp (traceF Eq count tick) 0 ⟨0⟩ := by
  gpaco_init
  let seed : Rel Nat Box := fun n s => n = 0 ∧ s = ⟨0⟩
  refine gpaco_cofix (l := seed) ?_ _ _ ⟨rfl,rfl⟩
  rintro g _ ih _ _ ⟨rfl,rfl⟩
  gpaco_step
  apply OptionRel.some
  refine ⟨rfl,?_⟩
  apply gpaco_clo tickContext _ _
  exact ⟨0,⟨0⟩,gpaco_base _ _ (.inl (ih _ _ ⟨rfl,rfl⟩)),rfl,rfl⟩

theorem countEmits (n i : Nat) : Emits count n (n+i) i := by
  induction i generalizing n with
  | zero => exact ⟨_,rfl⟩
  | succ i ih =>
    refine ⟨_,_,rfl,?_⟩
    rw [Nat.add_succ n i, ← Nat.succ_add]
    exact ih _

theorem tickEmits (i : Nat) : Emits tick ⟨0⟩ i i := by
  obtain ⟨_,rfl,h⟩ := trace_transport Eq divergingSimulation (countEmits 0 i)
  rw [Nat.zero_add] at h
  exact h

@[parametric] theorem counterRead : Rel.arr boxRel Eq id Box.val :=
  fun _ _ h => h

@[parametric] theorem emitsBridge :
    Rel.arr boxRel (Rel.arr Eq (Rel.arr Eq PropImp)) (Emits count) (Emits tick) := by
  have steps : Rel.arr boxRel (OptionRel (ProdRel Eq boxRel)) count tick := by
    rintro _ _ rfl
    exact .some ⟨rfl,rfl⟩
  rintro n s p _ o rfl _ i rfl e
  have sim := machine_transport OptionRel Eq count tick optionMono steps n s p
  obtain ⟨_,rfl,h⟩ := trace_transport Eq sim e
  exact h

theorem allTicks : ∀ (s : Box) (i : Nat), Emits tick s (s.val + i) i := by
  transfer [boxRel]
  exact countEmits

end Infinite

-- A failed index check makes a pair impossible even when the
-- constructors and all of their payloads agree.
example : ¬ Vec.Rel (@Eq Nat) Nat.lt .nil .nil :=
  fun h => Nat.lt_irrefl _ (Vec.rel_index h)

-- The length witnesses can genuinely differ.
inductive Span (A : Type) : Nat → Type where
  | point (n : Nat) : A → Span A n
  | shift {n} : Span A n → Span A (n+1)
#derive_indexed_rel Span

example (n : Nat) (x : Nat) :
    Span.Rel boxRel Nat.lt (.shift (.point n x)) (.shift (.point (n+1) ⟨x⟩)) := by
  have lt := Nat.lt_succ_self n
  exact Span.shift_rel lt (Span.point_rel lt rfl lt) (Nat.succ_lt_succ lt)

theorem typingTransfer : ∀ (Γ : List Box) (x : Box), HasType Box (x :: Γ) x .num := by
  transfer [ListRel boxRel, boxRel]
  guard_target = ∀ (Γ : List Nat) (x : Nat), HasType Nat (x :: Γ) x .num
  exact fun _ _ => .hd

example (x : Nat) :
    Step.Rel (A1 := Nat.succ) (B1 := Infinite.inc) boxRel boxRel
      x (Nat.succ x) ⟨x⟩ (Infinite.inc ⟨x⟩) := by
  eapply Step.go_rel
  all_goals rfl

-- Lean promotes n to a parameter. The rule still has to relate its
-- input, and the source constructor name must remain available.
inductive Increment : Nat → Nat → Prop where
  | mk (n) : Increment n (n + 1)

#derive_indexed_rel Increment

theorem incrementTransport (n : Nat) :
    ∃ s, Step Box Infinite.inc ⟨n⟩ s ∧ boxRel (n+1) s := by
  letI : Increment.Rules boxRel boxRel (Step Box Infinite.inc) := {
    mk := by
      rintro _ s rfl
      exact ⟨_,.go s,rfl⟩ }
  exact Increment.rel_sim boxRel boxRel (Step Box Infinite.inc) (.mk n) ⟨n⟩ rfl

-- A guarded hypothesis cannot supply a transition of a dead machine.
def dead : RelFn Nat Nat := ⟨fun _ => empty, fun _ _ _ h => h⟩

theorem guarded (g : Rel Nat Nat) (x y : Nat) : ¬ gpaco dead empty g x y := by
  intro h
  have p := gpaco_unfold x y h
  have q : companion dead (dead empty) x y :=
    (companion dead).mono (fun _ _ a => Or.elim a False.elim False.elim) x y p
  exact companion_compat empty x y q

#print axioms Vec.rel_comp
#print axioms HasType.rel_iff
#print axioms Step.rel_sim
#print axioms evalTransfer
#print axioms gpaco_cofix
#print axioms Infinite.streamEquiv
#print axioms Infinite.divergingSimulation
#print axioms Infinite.allTicks

open Lean Meta in
#eval show MetaM Unit from do
  let targets := #[``Vec.rel_comp, ``Vec.rel_split, ``Vec.rel_eq, ``Vec.rel_inv, ``Vec.rel_mono,
    ``At.rel_comp, ``At.rel_split, ``Term.rel_diag, ``Term.rel_comp, ``Table.rel_eq, ``Table.rel_comp, ``evalTransfer,
    ``Step.rel_sim, ``Step.rel_comp, ``HasType.rel_forward, ``HasType.rel_total, ``HasType.rel_iff,
    ``guarded, ``Span.rel_comp, ``typingTransfer, ``typingIff, ``typingTransport, ``stepSimulation,
    ``incrementTransport, ``paco_acc, ``paco_mon, ``paco_fold, ``paco_unfold,
    ``gpaco_init, ``gpaco_step, ``gpaco_gen, ``gpaco_clo, ``gpaco_cofix, ``gpaco_gupaco,
    ``gpaco_unfold, ``gpaco_final, ``gpaco_mon, ``bisim_diag, ``bisim_inv, ``bisim_comp,
    ``machine_context, ``stream_iff, ``Infinite.streamEquiv, ``Infinite.streamPac,
    ``Infinite.divergingSimulation, ``Infinite.tickEmits, ``Infinite.allTicks]
  let registered := parametricExt.getState (← getEnv)
  for n in #[``Vec.cons_rel, ``Term.plus_rel, ``HasType.hd_rel, ``Step.go_rel, ``Step.rel_imp] do
    unless registered.any (·.declName == n) do throwError "missing bridge {n}"
  for n in targets do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
  IO.println s!"[OK] Indexed transport and coinduction checked for {targets.size} declarations"

end IndexedTest
