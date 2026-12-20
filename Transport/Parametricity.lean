module
public import Lean
public meta import Lean

/-!
# Graded Binary Parametricity & Type-Directed Proof Transfer

Implements asymmetric graded binary parametricity inspired by:
- **Trocq** (Cohen, Crance, Mahboubi, arXiv:2310.14022): proof transfer for free without the
  univalence axiom, using asymmetric relational grades (`LeftTotal`, `RightTotal`,
  `LeftUnique`, `RightUnique`, and map-class hierarchy `M0`..`M3`).
- **Transport via Partial Galois Connections** (Kappelmann, arXiv:2303.05244): partial Galois
  connections, partial equivalence relations, dependent function relators, and domain-guarded
  universal transfer (`DomainRightTotal`, `PartialGalois`).

## Key Features
1. **Zero univalence axiom**: all relational grades and transfer combinators live in standard
   Lean 4 (`Prop` proof irrelevance collapses Trocq's `M4` coherence to `M3`).
2. **Variance-sensitive higher-order relator algebra**: `Rel.arr`, `Rel.darr`, polarity-graded
   `Prop` relators (`PropImp`, `PropRevImp`, `PropIff`), connective relators (`And`, `Or`,
   `Not`, `Imp`, `Iff`, `Eq`, `Ne`, `LE`, `LT`), and compositional container relators
   (`ListRel`, `ArrayRel`, `OptionRel`, `ExceptRel`, `ProdRel`, `SumRel`, `SubtypeRel`).
3. **Asymmetric quantifier transfer**:
   - `transfer_forall` (`[RightTotal R]`),
   - `transfer_forall_domain` (`[DomainRightTotal R Valid]` — injects concrete validity guards
     when transporting abstract universal theorems onto partial representations such as raw
     `ByteArray`, bounded `UInt64`, or partial quotients),
   - `transfer_exists` (`[LeftTotal R]`) and `transfer_exists_with_valid`.
4. **`MetaM` type-directed proof-term synthesizer** (`synthesizeRelTransfer`):
   - `@[parametric]` leaf bridge registry & `@[parametric_rel]` base relation registry,
   - Direct structural proof-term construction (no tactic search),
   - Exact minimal missing-bridge emission when a leaf operation lacks a `@[parametric]` proof,
   - Exposed via `#transport_parametric` command and `transport_parametric` tactic.
-/

namespace Transport.Parametricity

@[expose] public section

/-! ## Section 1: Core Relation Algebra -/

universe u v w u₁ v₁ u₂ v₂

/-- A heterogeneous binary relation between types (or propositions) `A` and `B`. -/
abbrev Rel (A : Sort u) (B : Sort v) := A → B → Prop

namespace Rel

/-- Converse / inverse of a relation (`R⁻¹`). -/
def inv {A : Sort u} {B : Sort v} (R : Rel A B) : Rel B A :=
  fun b a => R a b

/-- Relational composition (`R ∘ S`). -/
def comp {A : Sort u} {B : Sort v} {C : Sort w} (R : Rel A B) (S : Rel B C) : Rel A C :=
  fun a c => ∃ b, R a b ∧ S b c

/-- Refinement / inclusion ordering on relations (`R ≤ S`). -/
def sub {A : Sort u} {B : Sort v} (R S : Rel A B) : Prop :=
  ∀ a b, R a b → S a b

/-- Domain predicate of a relation (`in_dom R`). -/
def dom {A : Sort u} {B : Sort v} (R : Rel A B) : A → Prop :=
  fun a => ∃ b, R a b

/-- Codomain predicate of a relation (`in_codom R`). -/
def codom {A : Sort u} {B : Sort v} (R : Rel A B) : B → Prop :=
  fun b => ∃ a, R a b

/-- Field predicate of a homogeneous relation (`in_field R`). -/
def field {A : Sort u} (R : Rel A A) : A → Prop :=
  fun a => dom R a ∨ codom R a

/-- Function relator: contravariant in `R₁`, covariant in `R₂`. -/
def arr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    (R₁ : Rel A₁ B₁) (R₂ : Rel A₂ B₂) : Rel (A₁ → A₂) (B₁ → B₂) :=
  fun f g => ∀ a b, R₁ a b → R₂ (f a) (g b)

/-- Dependent function relator (Kappelmann arXiv:2303.05244 §3.2): target relation may depend on both
inputs and the witness that they are related. -/
def darr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : A₁ → Sort u₂} {B₂ : B₁ → Sort v₂}
    (R₁ : Rel A₁ B₁) (R₂ : ∀ a b, R₁ a b → Rel (A₂ a) (B₂ b)) :
    Rel ((a : A₁) → A₂ a) ((b : B₁) → B₂ b) :=
  fun f g => ∀ a b (h : R₁ a b), R₂ a b h (f a) (g b)

/-- Conditional / guarded relation (`rel_if` in Kappelmann §3.2). -/
def cond {A : Sort u} {B : Sort v} (C : A → B → Prop) (R : Rel A B) : Rel A B :=
  fun a b => C a b → R a b

/-- Monotonicity predicate (`R ⇛m S` in Kappelmann §3.2). -/
def mono {A : Sort u} {B : Sort v} (R : Rel A A) (S : Rel B B) (f : A → B) : Prop :=
  arr R S f f

/-- Monotone function relator (`R ⇛⊕ S` in Kappelmann §3.2). -/
def monoArr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    (R₁ : Rel A₁ A₁) (R₂ : Rel B₁ B₁) (S₁ : Rel A₂ A₂) (S₂ : Rel B₂ B₂)
    (T₁ : Rel A₁ B₁) (T₂ : Rel A₂ B₂) : Rel (A₁ → A₂) (B₁ → B₂) :=
  fun f g => arr T₁ T₂ f g ∧ mono R₁ S₁ f ∧ mono R₂ S₂ g

/-- Restrict a relation on the left by predicate `P`. -/
def restrictLeft {A : Sort u} {B : Sort v} (P : A → Prop) (R : Rel A B) : Rel A B :=
  fun a b => P a ∧ R a b

/-- Restrict a relation on the right by predicate `Q`. -/
def restrictRight {A : Sort u} {B : Sort v} (Q : B → Prop) (R : Rel A B) : Rel A B :=
  fun a b => Q b ∧ R a b

/-- Graph relation of a function `f : A → B`. -/
def graph {A : Sort u} {B : Sort v} (f : A → B) : Rel A B :=
  fun a b => f a = b

/-- Cograph relation of a function `g : B → A`. -/
def cograph {A : Sort u} {B : Sort v} (g : B → A) : Rel A B :=
  fun a b => a = g b

/-- Partial cograph relation of a partial decoder `decode : B → Option A`. -/
def partialCograph {A : Type u} {B : Type v} (decode : B → Option A) : Rel A B :=
  fun a b => decode b = some a

theorem inv_inv {A : Sort u} {B : Sort v} (R : Rel A B) : R.inv.inv = R := rfl

theorem arr_mono {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ R₁' : Rel A₁ B₁} {R₂ R₂' : Rel A₂ B₂}
    (h₁ : sub R₁' R₁) (h₂ : sub R₂ R₂') : sub (arr R₁ R₂) (arr R₁' R₂') :=
  fun _ _ hfg a b hab => h₂ _ _ (hfg a b (h₁ a b hab))

theorem arr_app {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} {f : A₁ → A₂} {g : B₁ → B₂}
    (hfg : arr R₁ R₂ f g) {a : A₁} {b : B₁} (hab : R₁ a b) : R₂ (f a) (g b) :=
  hfg a b hab

theorem arr_id {A : Sort u} {B : Sort v} (R : Rel A B) : arr R R id id :=
  fun _ _ h => h

theorem arr_compose {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {A₃ : Sort u} {B₃ : Sort v}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} {R₃ : Rel A₃ B₃}
    {f₁ : A₂ → A₃} {f₂ : B₂ → B₃} {g₁ : A₁ → A₂} {g₂ : B₁ → B₂}
    (hf : arr R₂ R₃ f₁ f₂) (hg : arr R₁ R₂ g₁ g₂) :
    arr R₁ R₃ (f₁ ∘ g₁) (f₂ ∘ g₂) :=
  fun a b hab => hf _ _ (hg a b hab)

theorem arr_comp {A₁ : Sort u₁} {B₁ : Sort v₁} {C₁ : Sort w}
    {A₂ : Sort u₂} {B₂ : Sort v₂} {C₂ : Sort u}
    {R₁ : Rel A₁ B₁} {S₁ : Rel B₁ C₁} {R₂ : Rel A₂ B₂} {S₂ : Rel B₂ C₂}
    {f : A₁ → A₂} {g : B₁ → B₂} {h : C₁ → C₂}
    (hfg : arr R₁ R₂ f g) (hgh : arr S₁ S₂ g h) :
    arr (comp R₁ S₁) (comp R₂ S₂) f h := by
  intro a c ⟨b, hab, hbc⟩
  exact ⟨g b, hfg a b hab, hgh b c hbc⟩

end Rel

/-! ## Section 2: Trocq Asymmetric Graded Relational Hierarchy (Zero Univalence) -/

/-- Every abstract element `a : A` has at least one concrete representative `b : B`
(Trocq grade `2a` on the left). Required for covariant `∃` and contravariant `∀`. -/
class LeftTotal {A : Sort u} {B : Sort v} (R : Rel A B) : Prop where
  leftTotal : ∀ a : A, ∃ b : B, R a b

/-- Every concrete element `b : B` is represented by at least one abstract element `a : A`
(Trocq grade `2a` on the right). Required for covariant `∀` and contravariant `∃`. -/
class RightTotal {A : Sort u} {B : Sort v} (R : Rel A B) : Prop where
  rightTotal : ∀ b : B, ∃ a : A, R a b

/-- Each concrete element `b : B` corresponds to at most one abstract element `a : A`
(injective decoding / Trocq grade `2b` on the right). Required for `b₁ = b₂ → a₁ = a₂`
and covariant `≠`. -/
class LeftUnique {A : Sort u} {B : Sort v} (R : Rel A B) : Prop where
  leftUnique : ∀ ⦃a₁ a₂ : A⦄ ⦃b : B⦄, R a₁ b → R a₂ b → a₁ = a₂

/-- Each abstract element `a : A` has at most one concrete representative `b : B`
(functional / Trocq grade `2b` on the left). Required for covariant `=`. -/
class RightUnique {A : Sort u} {B : Sort v} (R : Rel A B) : Prop where
  rightUnique : ∀ ⦃a : A⦄ ⦃b₁ b₂ : B⦄, R a b₁ → R a b₂ → b₁ = b₂

/-- Bi-total relation (`LeftTotal` and `RightTotal`). -/
class BiTotal {A : Sort u} {B : Sort v} (R : Rel A B) : Prop
    extends LeftTotal R, RightTotal R

/-- Bi-unique relation (`LeftUnique` and `RightUnique`). -/
class BiUnique {A : Sort u} {B : Sort v} (R : Rel A B) : Prop
    extends LeftUnique R, RightUnique R

/-- Domain-restricted left-totality: every `a : A` satisfying `ValidA a` has a related `b : B`. -/
class DomainLeftTotal {A : Sort u} {B : Sort v} (R : Rel A B) (ValidA : A → Prop) : Prop where
  domainLeftTotal : ∀ a : A, ValidA a → ∃ b : B, R a b

/-- Domain-restricted right-totality (partial quotients / subtypes): every `b : B` satisfying
`Valid b` decodes to some `a : A` with `R a b`. Enables `transfer_forall_domain` without
requiring `RightTotal R`! -/
class DomainRightTotal {A : Sort u} {B : Sort v} (R : Rel A B) (Valid : B → Prop) : Prop where
  domainRightTotal : ∀ b : B, Valid b → ∃ a : A, R a b

/-- Soundness of representation validity: any related `b : B` satisfies `Valid b`. -/
class RelImpliesValid {A : Sort u} {B : Sort v} (R : Rel A B) (Valid : B → Prop) : Prop where
  relImpliesValid : ∀ ⦃a : A⦄ ⦃b : B⦄, R a b → Valid b

/-- Soundness of left validity: any related `a : A` satisfies `ValidA a`. -/
class RelImpliesLeftValid {A : Sort u} {B : Sort v} (R : Rel A B) (ValidA : A → Prop) : Prop where
  relImpliesLeftValid : ∀ ⦃a : A⦄ ⦃b : B⦄, R a b → ValidA a

theorem DomainRightTotal.of_imp {A : Sort u} {B : Sort v} {R : Rel A B}
    {V₁ V₂ : B → Prop} [DomainRightTotal R V₁] (h : ∀ b, V₂ b → V₁ b) :
    DomainRightTotal R V₂ :=
  ⟨fun b hb => DomainRightTotal.domainRightTotal b (h b hb)⟩

theorem DomainLeftTotal.of_imp {A : Sort u} {B : Sort v} {R : Rel A B}
    {V₁ V₂ : A → Prop} [DomainLeftTotal R V₁] (h : ∀ a, V₂ a → V₁ a) :
    DomainLeftTotal R V₂ :=
  ⟨fun a ha => DomainLeftTotal.domainLeftTotal a (h a ha)⟩

/-- Trocq's map-class lattice grades (Cohen–Crance–Mahboubi arXiv:2310.14022, Def. 5–6).
Because Lean 4 has proof irrelevance for `Prop`, Trocq's `M4` coherence condition
`(g1 a b) ∘ (g2 a b) ≑ id` holds automatically on `Prop`-valued relations, collapsing `M4`
into `M3` with zero univalence axiom! -/
inductive MapGrade where
  | m0 | m1 | m2a | m2b | m3
  deriving DecidableEq, Repr, Inhabited

/-- Partial order on Trocq map grades: `m0 < m1 < {m2a, m2b} < m3` (`m2a`, `m2b` incomparable). -/
def MapGrade.le : MapGrade → MapGrade → Bool
  | .m0, _ => true
  | .m1, .m0 => false
  | .m1, _ => true
  | .m2a, .m2a | .m2a, .m3 => true
  | .m2a, _ => false
  | .m2b, .m2b | .m2b, .m3 => true
  | .m2b, _ => false
  | .m3, .m3 => true
  | .m3, _ => false

/-- Trocq `M2a`: a transport map `map : A → B` producing related values (`m a = b → R a b`). -/
structure HasG2a {A : Sort u} {B : Sort v} (R : Rel A B) where
  map : A → B
  g2a : ∀ a b, map a = b → R a b

/-- Trocq `M2b`: a function `map : A → B` tracking every related pair (`R a b → m a = b`). -/
structure HasG2b {A : Sort u} {B : Sort v} (R : Rel A B) where
  map : A → B
  g2b : ∀ a b, R a b → map a = b

/-- Trocq `M3`: both `G2a` and `G2b` for the same map (in Lean's `Prop`, equivalent to `M4`). -/
structure HasM3 {A : Sort u} {B : Sort v} (R : Rel A B) extends HasG2a R where
  g2b : ∀ a b, R a b → map a = b

def HasM3.toHasG2b {A : Sort u} {B : Sort v} {R : Rel A B} (h : HasM3 R) : HasG2b R :=
  ⟨h.map, h.g2b⟩

theorem HasG2a.toLeftTotal {A : Sort u} {B : Sort v} {R : Rel A B} (h : HasG2a R) :
    LeftTotal R :=
  ⟨fun a => ⟨h.map a, h.g2a a (h.map a) rfl⟩⟩

theorem HasG2b.toRightUnique {A : Sort u} {B : Sort v} {R : Rel A B} (h : HasG2b R) :
    RightUnique R :=
  ⟨fun _ _ _ h₁ h₂ => (h.g2b _ _ h₁).symm.trans (h.g2b _ _ h₂)⟩

theorem HasG2a.invToRightTotal {A : Sort u} {B : Sort v} {R : Rel A B} (h : HasG2a R.inv) :
    RightTotal R :=
  ⟨fun b => ⟨h.map b, h.g2a b (h.map b) rfl⟩⟩

theorem HasG2b.invToLeftUnique {A : Sort u} {B : Sort v} {R : Rel A B} (h : HasG2b R.inv) :
    LeftUnique R :=
  ⟨fun _ _ _ h₁ h₂ => (h.g2b _ _ h₁).symm.trans (h.g2b _ _ h₂)⟩

/-- Trocq `D→(2a, 0) = ((0, 2b), (2a, 0))`: constructive arrow lift of `HasG2a` (no choice!). -/
def HasG2a.arr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂}
    (h₁ : HasG2b R₁.inv) (h₂ : HasG2a R₂) : HasG2a (Rel.arr R₁ R₂) where
  map f b := h₂.map (f (h₁.map b))
  g2a f g hfg a b hab := by
    subst hfg
    dsimp only
    have ha : h₁.map b = a := h₁.g2b b a hab
    rw [ha]
    exact h₂.g2a (f a) (h₂.map (f a)) rfl

/-- Trocq `D→(2b, 0) = ((0, 2a), (2b, 0))`: arrow lift of `HasG2b`. -/
def HasG2b.arr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂}
    (h₁ : HasG2a R₁.inv) (h₂ : HasG2b R₂) : HasG2b (Rel.arr R₁ R₂) where
  map f b := h₂.map (f (h₁.map b))
  g2b f g hfg := by
    funext b
    exact h₂.g2b (f (h₁.map b)) (g b) (hfg (h₁.map b) b (h₁.g2a b (h₁.map b) rfl))

/-- Trocq `D→(3, 0) = ((0, 3), (3, 0))`: arrow lift of `HasM3`. -/
def HasM3.arr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂}
    (h₁ : HasM3 R₁.inv) (h₂ : HasM3 R₂) : HasM3 (Rel.arr R₁ R₂) where
  map f b := h₂.map (f (h₁.map b))
  g2a := (HasG2a.arr h₁.toHasG2b h₂.toHasG2a).g2a
  g2b := (HasG2b.arr h₁.toHasG2a h₂.toHasG2b).g2b

/-- Constructive `LeftTotal` on `Rel.arr` from Trocq maps (zero `Classical.choice`). -/
theorem arr_leftTotal_of_maps {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂}
    (h₁ : HasG2b R₁.inv) (h₂ : HasG2a R₂) : LeftTotal (Rel.arr R₁ R₂) :=
  (HasG2a.arr h₁ h₂).toLeftTotal

/-- Constructive `RightTotal` on `Rel.arr` from Trocq maps (zero `Classical.choice`). -/
theorem arr_rightTotal_of_maps {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂}
    (h₁ : HasG2b R₁) (h₂ : HasG2a R₂.inv) : RightTotal (Rel.arr R₁ R₂) := by
  refine ⟨fun g => ⟨fun a => h₂.map (g (h₁.map a)), fun a b hab => ?_⟩⟩
  dsimp only
  have hb : h₁.map a = b := h₁.g2b a b hab
  rw [hb]
  exact h₂.g2a (g b) (h₂.map (g b)) rfl

/-! ### Base Instances for `Eq`, `Rel.inv`, `Rel.comp`, `Rel.arr`, `Rel.graph`, `Rel.partialCograph` -/

instance instLeftTotalEq {A : Sort u} : LeftTotal (@Eq A) := ⟨fun a => ⟨a, rfl⟩⟩
instance instRightTotalEq {A : Sort u} : RightTotal (@Eq A) := ⟨fun a => ⟨a, rfl⟩⟩
instance instLeftUniqueEq {A : Sort u} : LeftUnique (@Eq A) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂.symm⟩
instance instRightUniqueEq {A : Sort u} : RightUnique (@Eq A) := ⟨fun _ _ _ h₁ h₂ => h₁.symm.trans h₂⟩
instance instBiTotalEq {A : Sort u} : BiTotal (@Eq A) := {}
instance instBiUniqueEq {A : Sort u} : BiUnique (@Eq A) := {}
instance instDomainRightTotalEq {A : Sort u} : DomainRightTotal (@Eq A) (fun _ => True) :=
  ⟨fun a _ => ⟨a, rfl⟩⟩
instance instDomainLeftTotalEq {A : Sort u} : DomainLeftTotal (@Eq A) (fun _ => True) :=
  ⟨fun a _ => ⟨a, rfl⟩⟩

instance instLeftTotalInv {A : Sort u} {B : Sort v} {R : Rel A B} [RightTotal R] :
    LeftTotal R.inv := ⟨fun b => RightTotal.rightTotal (R := R) b⟩
instance instRightTotalInv {A : Sort u} {B : Sort v} {R : Rel A B} [LeftTotal R] :
    RightTotal R.inv := ⟨fun a => LeftTotal.leftTotal (R := R) a⟩
instance instLeftUniqueInv {A : Sort u} {B : Sort v} {R : Rel A B} [RightUnique R] :
    LeftUnique R.inv := ⟨fun _ _ _ h₁ h₂ => RightUnique.rightUnique (R := R) h₁ h₂⟩
instance instRightUniqueInv {A : Sort u} {B : Sort v} {R : Rel A B} [LeftUnique R] :
    RightUnique R.inv := ⟨fun _ _ _ h₁ h₂ => LeftUnique.leftUnique (R := R) h₁ h₂⟩
instance instDomainRightTotalInv {A : Sort u} {B : Sort v} {R : Rel A B} {V : A → Prop}
    [DomainLeftTotal R V] : DomainRightTotal R.inv V :=
  ⟨fun a ha => DomainLeftTotal.domainLeftTotal (R := R) a ha⟩
instance instDomainLeftTotalInv {A : Sort u} {B : Sort v} {R : Rel A B} {V : B → Prop}
    [DomainRightTotal R V] : DomainLeftTotal R.inv V :=
  ⟨fun b hb => DomainRightTotal.domainRightTotal (R := R) b hb⟩

instance instLeftTotalComp {A : Sort u} {B : Sort v} {C : Sort w}
    {R : Rel A B} {S : Rel B C} [LeftTotal R] [LeftTotal S] : LeftTotal (R.comp S) :=
  ⟨fun a =>
    let ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
    let ⟨c, hbc⟩ := LeftTotal.leftTotal (R := S) b
    ⟨c, b, hab, hbc⟩⟩

instance instRightTotalComp {A : Sort u} {B : Sort v} {C : Sort w}
    {R : Rel A B} {S : Rel B C} [RightTotal R] [RightTotal S] : RightTotal (R.comp S) :=
  ⟨fun c =>
    let ⟨b, hbc⟩ := RightTotal.rightTotal (R := S) c
    let ⟨a, hab⟩ := RightTotal.rightTotal (R := R) b
    ⟨a, b, hab, hbc⟩⟩

instance instLeftUniqueComp {A : Sort u} {B : Sort v} {C : Sort w}
    {R : Rel A B} {S : Rel B C} [LeftUnique R] [LeftUnique S] : LeftUnique (R.comp S) :=
  ⟨fun _ _ _ ⟨b₁, h₁, k₁⟩ ⟨b₂, h₂, k₂⟩ => by
    have hb : b₁ = b₂ := LeftUnique.leftUnique k₁ k₂
    subst hb
    exact LeftUnique.leftUnique h₁ h₂⟩

instance instRightUniqueComp {A : Sort u} {B : Sort v} {C : Sort w}
    {R : Rel A B} {S : Rel B C} [RightUnique R] [RightUnique S] : RightUnique (R.comp S) :=
  ⟨fun _ _ _ ⟨b₁, h₁, k₁⟩ ⟨b₂, h₂, k₂⟩ => by
    have hb : b₁ = b₂ := RightUnique.rightUnique h₁ h₂
    subst hb
    exact RightUnique.rightUnique k₁ k₂⟩

instance instDomainRightTotalComp {A : Sort u} {B : Sort v} {C : Sort w}
    {R : Rel A B} {S : Rel B C} {V : C → Prop} [RightTotal R] [DomainRightTotal S V] :
    DomainRightTotal (R.comp S) V :=
  ⟨fun c hc =>
    let ⟨b, hbc⟩ := DomainRightTotal.domainRightTotal (R := S) c hc
    let ⟨a, hab⟩ := RightTotal.rightTotal (R := R) b
    ⟨a, b, hab, hbc⟩⟩

instance instLeftUniqueArr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [LeftTotal R₁] [LeftUnique R₂] :
    LeftUnique (Rel.arr R₁ R₂) :=
  ⟨fun _ _ _ h₁ h₂ => funext fun a =>
    let ⟨b, hab⟩ := LeftTotal.leftTotal (R := R₁) a
    LeftUnique.leftUnique (h₁ a b hab) (h₂ a b hab)⟩

instance instRightUniqueArr {A₁ : Sort u₁} {B₁ : Sort v₁} {A₂ : Sort u₂} {B₂ : Sort v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [RightTotal R₁] [RightUnique R₂] :
    RightUnique (Rel.arr R₁ R₂) :=
  ⟨fun _ _ _ h₁ h₂ => funext fun b =>
    let ⟨a, hab⟩ := RightTotal.rightTotal (R := R₁) b
    RightUnique.rightUnique (h₁ a b hab) (h₂ a b hab)⟩

instance instLeftTotalGraph {A : Sort u} {B : Sort v} (f : A → B) :
    LeftTotal (Rel.graph f) := ⟨fun a => ⟨f a, rfl⟩⟩

instance instRightUniqueGraph {A : Sort u} {B : Sort v} (f : A → B) :
    RightUnique (Rel.graph f) := ⟨fun _ _ _ h₁ h₂ => h₁.symm.trans h₂⟩

instance instRightTotalCograph {A : Sort u} {B : Sort v} (g : B → A) :
    RightTotal (Rel.cograph g) := ⟨fun b => ⟨g b, rfl⟩⟩

instance instLeftUniqueCograph {A : Sort u} {B : Sort v} (g : B → A) :
    LeftUnique (Rel.cograph g) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂.symm⟩

instance instLeftUniquePartialCograph {A : Type u} {B : Type v} (decode : B → Option A) :
    LeftUnique (Rel.partialCograph decode) :=
  ⟨fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)⟩

instance instDomainRightTotalPartialCograph {A : Type u} {B : Type v} (decode : B → Option A) :
    DomainRightTotal (Rel.partialCograph decode) (fun b => (decode b).isSome) :=
  ⟨fun b hb => by
    cases hd : decode b with
    | none => simp [hd] at hb
    | some a => exact ⟨a, hd⟩⟩

/-! ## Section 3: Kappelmann Partial Galois Connections & Codec `PartialGalois` -/

/-- Kappelmann's Galois relator (`L /` in arXiv:2303.05244 §3.3). -/
def galoisRel {A : Sort u} {B : Sort v} (L : Rel A A) (R : Rel B B) (r : B → A) : Rel A B :=
  fun a b => Rel.codom R b ∧ L a (r b)

/-- Kappelmann's Partial Galois Connection (`L ⊣ R l r`, arXiv:2303.05244 §3.4). -/
structure PartialGaloisConn {A : Sort u} {B : Sort v}
    (L : Rel A A) (R : Rel B B) (l : A → B) (r : B → A) : Prop where
  galoisProp : ∀ a b, Rel.dom L a → Rel.codom R b → (L a (r b) ↔ R (l a) b)
  monoL : Rel.mono L R l
  monoR : Rel.mono R L r

/-- Kappelmann's Partial Galois Equivalence (`L ≡G R l r`, two-sided partial Galois connection). -/
structure PartialGaloisEquiv {A : Sort u} {B : Sort v}
    (L : Rel A A) (R : Rel B B) (l : A → B) (r : B → A) : Prop where
  fwd : PartialGaloisConn L R l r
  bwd : PartialGaloisConn R L r l

theorem PartialGaloisConn.id {A : Sort u} (L : Rel A A) :
    PartialGaloisConn L L _root_.id _root_.id where
  galoisProp _ _ _ _ := Iff.rfl
  monoL _ _ h := h
  monoR _ _ h := h

theorem PartialGaloisConn.comp {A : Sort u} {B : Sort v} {C : Sort w}
    {L₁ : Rel A A} {M : Rel B B} {R₂ : Rel C C}
    {l₁ : A → B} {r₁ : B → A} {l₂ : B → C} {r₂ : C → B}
    (h₁ : PartialGaloisConn L₁ M l₁ r₁) (h₂ : PartialGaloisConn M R₂ l₂ r₂) :
    PartialGaloisConn L₁ R₂ (l₂ ∘ l₁) (r₁ ∘ r₂) where
  galoisProp a c ha hc := by
    have hdomM : Rel.dom M (l₁ a) :=
      let ⟨a', ha'⟩ := ha
      ⟨l₁ a', h₁.monoL a a' ha'⟩
    have hcodM : Rel.codom M (r₂ c) :=
      let ⟨c', hc'⟩ := hc
      ⟨r₂ c', h₂.monoR c' c hc'⟩
    exact (h₁.galoisProp a (r₂ c) ha hcodM).trans (h₂.galoisProp (l₁ a) c hdomM hc)
  monoL a₁ a₂ h := h₂.monoL _ _ (h₁.monoL a₁ a₂ h)
  monoR c₁ c₂ h := h₁.monoR _ _ (h₂.monoR c₁ c₂ h)

theorem PartialGaloisEquiv.symm {A : Sort u} {B : Sort v}
    {L : Rel A A} {R : Rel B B} {l : A → B} {r : B → A}
    (h : PartialGaloisEquiv L R l r) : PartialGaloisEquiv R L r l :=
  ⟨h.bwd, h.fwd⟩

theorem PartialGaloisEquiv.comp {A : Sort u} {B : Sort v} {C : Sort w}
    {L₁ : Rel A A} {M : Rel B B} {R₂ : Rel C C}
    {l₁ : A → B} {r₁ : B → A} {l₂ : B → C} {r₂ : C → B}
    (h₁ : PartialGaloisEquiv L₁ M l₁ r₁) (h₂ : PartialGaloisEquiv M R₂ l₂ r₂) :
    PartialGaloisEquiv L₁ R₂ (l₂ ∘ l₁) (r₁ ∘ r₂) :=
  ⟨h₁.fwd.comp h₂.fwd, h₂.bwd.comp h₁.bwd⟩

/-- Concrete codec-backed Partial Galois relation between an abstract type `A` and a (possibly
partial, non-canonical) concrete representation `B`:
- `encode : A → B` witnesses `LeftTotal R`,
- `decode : B → Option A` characterizes `R` (`decode b = some a ↔ R a b`), witnessing
  `LeftUnique R` and `DomainRightTotal R (fun b => (decode b).isSome)`.
Notice this does **NOT** require `RightTotal R` (invalid concrete values decode to `none`)
and does **NOT** require `RightUnique R` (multiple concrete representations may decode to the
same abstract value, e.g. padded buffers or non-canonical layouts — not an isomorphism!). -/
class PartialGalois {A : Type u} {B : Type v}
    (R : Rel A B) (encode : outParam (A → B)) (decode : outParam (B → Option A)) : Prop where
  encode_rel : ∀ a : A, R a (encode a)
  decode_some_iff : ∀ (a : A) (b : B), decode b = some a ↔ R a b

namespace PartialGalois

theorem decode_encode {A : Type u} {B : Type v} (R : Rel A B) {encode : A → B}
    {decode : B → Option A} [PartialGalois R encode decode] (a : A) :
    decode (encode a) = some a :=
  (decode_some_iff (R := R) a (encode a)).mpr (encode_rel (R := R) a)

instance (priority := 100) toLeftTotal {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    LeftTotal R :=
  ⟨fun a => ⟨encode a, encode_rel (R := R) a⟩⟩

instance (priority := 100) toLeftUnique {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    LeftUnique R :=
  ⟨fun a₁ a₂ b h₁ h₂ => by
    have d₁ : decode b = some a₁ := (decode_some_iff (R := R) a₁ b).mpr h₁
    have d₂ : decode b = some a₂ := (decode_some_iff (R := R) a₂ b).mpr h₂
    exact Option.some.inj (d₁.symm.trans d₂)⟩

instance (priority := 100) toDomainRightTotal {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    DomainRightTotal R (fun b => (decode b).isSome) :=
  ⟨fun b hb => by
    cases hd : decode b with
    | none => simp [hd] at hb
    | some a => exact ⟨a, (decode_some_iff (R := R) a b).mp hd⟩⟩

instance (priority := 100) toRelImpliesValid {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    RelImpliesValid R (fun b => (decode b).isSome) :=
  ⟨fun a b hab => by
    have hd : decode b = some a := (decode_some_iff (R := R) a b).mpr hab
    simp [hd]⟩

/-- Upgrade any user validity predicate `Valid` that implies `(decode b).isSome` to
`DomainRightTotal R Valid`. -/
theorem domainRightTotal_of_imp {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode]
    {Valid : B → Prop} (h : ∀ b, Valid b → (decode b).isSome) :
    DomainRightTotal R Valid :=
  DomainRightTotal.of_imp (V₁ := fun b => (decode b).isSome) h

/-- Every `PartialGalois R encode decode` induces a genuine Kappelmann `PartialGaloisEquiv`
between `@Eq (Option A)` on `Option A` and the induced PER on `B` identifying concrete values
that decode to the same abstract value. -/
theorem toPartialGaloisEquiv {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] [Inhabited B] :
    PartialGaloisEquiv
      (fun o₁ o₂ : Option A => o₁.isSome ∧ o₁ = o₂)
      (fun b₁ b₂ : B => (decode b₁).isSome ∧ decode b₁ = decode b₂)
      (fun o => match o with | some a => encode a | none => default)
      decode := by
  have hde : ∀ a, decode (encode a) = some a := decode_encode R
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro o b ⟨_, ho, _⟩ ⟨_, _, _⟩
    cases o with
    | none => simp at ho
    | some a =>
      constructor
      · intro ⟨_, heq⟩
        exact ⟨by rw [hde a]; rfl, (hde a).trans heq⟩
      · intro ⟨_, heq⟩
        exact ⟨rfl, (hde a).symm.trans heq⟩
  · intro o₁ o₂ ⟨ho₁, heq⟩
    subst heq
    cases o₁ with
    | none => simp at ho₁
    | some a => exact ⟨by rw [hde a]; rfl, rfl⟩
  · intro b₁ b₂ ⟨hb₁, heq⟩
    exact ⟨hb₁, heq⟩
  · intro b o ⟨_, hb', _⟩ ⟨o', ho', ho'eq⟩
    cases o with
    | none =>
      rw [ho'eq] at ho'
      simp at ho'
    | some a =>
      constructor
      · intro ⟨_, heq⟩
        exact ⟨hb', heq.trans (hde a)⟩
      · intro ⟨_, heq⟩
        exact ⟨hb', heq.trans (hde a).symm⟩
  · intro b₁ b₂ ⟨hb₁, heq⟩
    exact ⟨hb₁, heq⟩
  · intro o₁ o₂ ⟨ho₁, heq⟩
    subst heq
    cases o₁ with
    | none => simp at ho₁
    | some a => exact ⟨by rw [hde a]; rfl, rfl⟩

/-- Identity closure for `PartialGalois`. -/
theorem id (A : Type u) : PartialGalois (@Eq A) _root_.id some where
  encode_rel _ := rfl
  decode_some_iff _ _ := ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- Unconditional composition closure for `PartialGalois` (uses `LeftUnique` of `R₂`,
requiring NO `RightUnique` on either side!). -/
theorem comp {A : Type u} {B : Type v} {C : Type w}
    {R₁ : Rel A B} {R₂ : Rel B C}
    {e₁ : A → B} {d₁ : B → Option A} {e₂ : B → C} {d₂ : C → Option B}
    [PartialGalois R₁ e₁ d₁] [PartialGalois R₂ e₂ d₂] :
    PartialGalois (R₁.comp R₂) (e₂ ∘ e₁) (fun c => (d₂ c).bind d₁) where
  encode_rel a := ⟨e₁ a, encode_rel a, encode_rel (e₁ a)⟩
  decode_some_iff a c := by
    constructor
    · intro h
      cases hd₂ : d₂ c with
      | none => simp [hd₂] at h
      | some b =>
        simp [hd₂] at h
        exact ⟨b, (decode_some_iff a b).mp h, (decode_some_iff b c).mp hd₂⟩
    · intro ⟨b, hab, hbc⟩
      have hd₂ : d₂ c = some b := (decode_some_iff b c).mpr hbc
      have hd₁ : d₁ b = some a := (decode_some_iff a b).mpr hab
      simp [hd₂, hd₁]

end PartialGalois

/-! ## Section 4: Polarity-Graded `Prop` Relators & Asymmetric Quantifier Transfer -/

/-- Polarity of propositional proof transfer. -/
inductive Polarity where
  | pos | neg | bi
  deriving DecidableEq, Repr, Inhabited

/-- Flip polarity across contravariant positions (`→` premise, `¬`, `≠`). -/
meta def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos
  | .bi  => .bi

/-- Covariant implication relation on `Prop`. -/
abbrev PropImp (P Q : Prop) : Prop := P → Q

/-- Contravariant implication relation on `Prop`. -/
abbrev PropRevImp (P Q : Prop) : Prop := Q → P

/-- Invariant bi-implication relation on `Prop`. -/
abbrev PropIff (P Q : Prop) : Prop := P ↔ Q

/-- Polarity-indexed relation on `Prop`. -/
def PropRel : Polarity → Rel Prop Prop
  | .pos => PropImp
  | .neg => PropRevImp
  | .bi  => PropIff

theorem propImp_refl (P : Prop) : PropImp P P := id
theorem propRevImp_refl (P : Prop) : PropRevImp P P := id
theorem propIff_refl (P : Prop) : PropIff P P := Iff.rfl

theorem propIff_to_imp {P Q : Prop} (h : PropIff P Q) : PropImp P Q := h.mp
theorem propIff_to_revImp {P Q : Prop} (h : PropIff P Q) : PropRevImp P Q := h.mpr
theorem propImp_trans {P Q R : Prop} (h₁ : PropImp P Q) (h₂ : PropImp Q R) : PropImp P R :=
  fun hp => h₂ (h₁ hp)
theorem propRevImp_trans {P Q R : Prop} (h₁ : PropRevImp P Q) (h₂ : PropRevImp Q R) :
    PropRevImp P R := fun hr => h₁ (h₂ hr)

/-! ### Connective Relators (Variance-Sensitive) -/

theorem rel_true_bi : PropIff True True := Iff.rfl
theorem rel_false_bi : PropIff False False := Iff.rfl

theorem rel_imp_pos {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropRevImp P₁ Q₁) (h₂ : PropImp P₂ Q₂) : PropImp (P₁ → P₂) (Q₁ → Q₂) :=
  fun hp hq₁ => h₂ (hp (h₁ hq₁))

theorem rel_imp_neg {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropImp P₁ Q₁) (h₂ : PropRevImp P₂ Q₂) : PropRevImp (P₁ → P₂) (Q₁ → Q₂) :=
  fun hq hp₁ => h₂ (hq (h₁ hp₁))

theorem rel_imp_bi {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropIff P₁ Q₁) (h₂ : PropIff P₂ Q₂) : PropIff (P₁ → P₂) (Q₁ → Q₂) :=
  ⟨rel_imp_pos h₁.mpr h₂.mp, rel_imp_neg h₁.mp h₂.mpr⟩

theorem rel_and_pos {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropImp P₁ Q₁) (h₂ : PropImp P₂ Q₂) : PropImp (P₁ ∧ P₂) (Q₁ ∧ Q₂) :=
  fun ⟨hp₁, hp₂⟩ => ⟨h₁ hp₁, h₂ hp₂⟩

theorem rel_and_neg {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropRevImp P₁ Q₁) (h₂ : PropRevImp P₂ Q₂) : PropRevImp (P₁ ∧ P₂) (Q₁ ∧ Q₂) :=
  fun ⟨hq₁, hq₂⟩ => ⟨h₁ hq₁, h₂ hq₂⟩

theorem rel_and_bi {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropIff P₁ Q₁) (h₂ : PropIff P₂ Q₂) : PropIff (P₁ ∧ P₂) (Q₁ ∧ Q₂) :=
  ⟨rel_and_pos h₁.mp h₂.mp, rel_and_neg h₁.mpr h₂.mpr⟩

theorem rel_or_pos {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropImp P₁ Q₁) (h₂ : PropImp P₂ Q₂) : PropImp (P₁ ∨ P₂) (Q₁ ∨ Q₂) :=
  fun h => h.elim (fun p => Or.inl (h₁ p)) (fun p => Or.inr (h₂ p))

theorem rel_or_neg {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropRevImp P₁ Q₁) (h₂ : PropRevImp P₂ Q₂) : PropRevImp (P₁ ∨ P₂) (Q₁ ∨ Q₂) :=
  fun h => h.elim (fun q => Or.inl (h₁ q)) (fun q => Or.inr (h₂ q))

theorem rel_or_bi {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropIff P₁ Q₁) (h₂ : PropIff P₂ Q₂) : PropIff (P₁ ∨ P₂) (Q₁ ∨ Q₂) :=
  ⟨rel_or_pos h₁.mp h₂.mp, rel_or_neg h₁.mpr h₂.mpr⟩

theorem rel_not_pos {P Q : Prop} (h : PropRevImp P Q) : PropImp (¬ P) (¬ Q) :=
  fun hnp hq => hnp (h hq)

theorem rel_not_neg {P Q : Prop} (h : PropImp P Q) : PropRevImp (¬ P) (¬ Q) :=
  fun hnq hp => hnq (h hp)

theorem rel_not_bi {P Q : Prop} (h : PropIff P Q) : PropIff (¬ P) (¬ Q) :=
  ⟨rel_not_pos h.mpr, rel_not_neg h.mp⟩

theorem rel_iff_pos {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropIff P₁ Q₁) (h₂ : PropIff P₂ Q₂) : PropImp (P₁ ↔ P₂) (Q₁ ↔ Q₂) :=
  fun hp => ⟨fun hq₁ => h₂.mp (hp.mp (h₁.mpr hq₁)), fun hq₂ => h₁.mp (hp.mpr (h₂.mpr hq₂))⟩

theorem rel_iff_neg {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropIff P₁ Q₁) (h₂ : PropIff P₂ Q₂) : PropRevImp (P₁ ↔ P₂) (Q₁ ↔ Q₂) :=
  fun hq => ⟨fun hp₁ => h₂.mpr (hq.mp (h₁.mp hp₁)), fun hp₂ => h₁.mpr (hq.mpr (h₂.mp hp₂))⟩

theorem rel_iff_bi {P₁ Q₁ P₂ Q₂ : Prop}
    (h₁ : PropIff P₁ Q₁) (h₂ : PropIff P₂ Q₂) : PropIff (P₁ ↔ P₂) (Q₁ ↔ Q₂) :=
  ⟨rel_iff_pos h₁ h₂, rel_iff_neg h₁ h₂⟩

/-! ### Equality, Disequality, and Order Relators -/

theorem rel_eq_pos {A : Sort u} {B : Sort v} {R : Rel A B} [RightUnique R] :
    Rel.arr R (Rel.arr R PropImp) (@Eq A) (@Eq B) := by
  intro a₁ b₁ h₁ a₂ b₂ h₂ ha
  subst ha
  exact RightUnique.rightUnique h₁ h₂

theorem rel_eq_neg {A : Sort u} {B : Sort v} {R : Rel A B} [LeftUnique R] :
    Rel.arr R (Rel.arr R PropRevImp) (@Eq A) (@Eq B) := by
  intro a₁ b₁ h₁ a₂ b₂ h₂ hb
  subst hb
  exact LeftUnique.leftUnique h₁ h₂

theorem rel_eq_bi {A : Sort u} {B : Sort v} {R : Rel A B} [LeftUnique R] [RightUnique R] :
    Rel.arr R (Rel.arr R PropIff) (@Eq A) (@Eq B) :=
  fun a₁ b₁ h₁ a₂ b₂ h₂ => ⟨rel_eq_pos a₁ b₁ h₁ a₂ b₂ h₂, rel_eq_neg a₁ b₁ h₁ a₂ b₂ h₂⟩

theorem rel_eq_self {A : Sort u} :
    Rel.arr (@Eq A) (Rel.arr (@Eq A) PropIff) (@Eq A) (@Eq A) := by
  intro a₁ b₁ h₁ a₂ b₂ h₂
  subst h₁; subst h₂; exact Iff.rfl

/-- Covariant `≠` requires `LeftUnique` (NOT `RightUnique`!), because `¬` flips polarity! -/
theorem rel_ne_pos {A : Sort u} {B : Sort v} {R : Rel A B} [LeftUnique R] :
    Rel.arr R (Rel.arr R PropImp) (@Ne A) (@Ne B) :=
  fun a₁ b₁ h₁ a₂ b₂ h₂ hne heq => hne (rel_eq_neg a₁ b₁ h₁ a₂ b₂ h₂ heq)

theorem rel_ne_neg {A : Sort u} {B : Sort v} {R : Rel A B} [RightUnique R] :
    Rel.arr R (Rel.arr R PropRevImp) (@Ne A) (@Ne B) :=
  fun a₁ b₁ h₁ a₂ b₂ h₂ hne heq => hne (rel_eq_pos a₁ b₁ h₁ a₂ b₂ h₂ heq)

theorem rel_ne_bi {A : Sort u} {B : Sort v} {R : Rel A B} [LeftUnique R] [RightUnique R] :
    Rel.arr R (Rel.arr R PropIff) (@Ne A) (@Ne B) :=
  fun a₁ b₁ h₁ a₂ b₂ h₂ => ⟨rel_ne_pos a₁ b₁ h₁ a₂ b₂ h₂, rel_ne_neg a₁ b₁ h₁ a₂ b₂ h₂⟩

theorem rel_ne_self {A : Sort u} :
    Rel.arr (@Eq A) (Rel.arr (@Eq A) PropIff) (@Ne A) (@Ne A) := by
  intro a₁ b₁ h₁ a₂ b₂ h₂
  subst h₁; subst h₂; exact Iff.rfl

/-- `R` preserves `≤` from `A` to `B`. -/
class RelMonoLE {A : Type u} {B : Type v} [LE A] [LE B] (R : Rel A B) : Prop where
  monoLE : Rel.arr R (Rel.arr R PropImp) (· ≤ ·) (· ≤ ·)

/-- `R` reflects `≤` from `B` to `A`. -/
class RelReflectLE {A : Type u} {B : Type v} [LE A] [LE B] (R : Rel A B) : Prop where
  reflectLE : Rel.arr R (Rel.arr R PropRevImp) (· ≤ ·) (· ≤ ·)

/-- `R` preserves `<` from `A` to `B`. -/
class RelMonoLT {A : Type u} {B : Type v} [LT A] [LT B] (R : Rel A B) : Prop where
  monoLT : Rel.arr R (Rel.arr R PropImp) (· < ·) (· < ·)

/-- `R` reflects `<` from `B` to `A`. -/
class RelReflectLT {A : Type u} {B : Type v} [LT A] [LT B] (R : Rel A B) : Prop where
  reflectLT : Rel.arr R (Rel.arr R PropRevImp) (· < ·) (· < ·)

instance instRelMonoLESelf {A : Type u} [LE A] : RelMonoLE (@Eq A) :=
  ⟨fun _ _ h₁ _ _ h₂ hle => h₁ ▸ h₂ ▸ hle⟩
instance instRelReflectLESelf {A : Type u} [LE A] : RelReflectLE (@Eq A) :=
  ⟨fun _ _ h₁ _ _ h₂ hle => h₁.symm ▸ h₂.symm ▸ hle⟩
instance instRelMonoLTSelf {A : Type u} [LT A] : RelMonoLT (@Eq A) :=
  ⟨fun _ _ h₁ _ _ h₂ hlt => h₁ ▸ h₂ ▸ hlt⟩
instance instRelReflectLTSelf {A : Type u} [LT A] : RelReflectLT (@Eq A) :=
  ⟨fun _ _ h₁ _ _ h₂ hlt => h₁.symm ▸ h₂.symm ▸ hlt⟩

theorem rel_le_pos {A : Type u} {B : Type v} [LE A] [LE B] {R : Rel A B} [RelMonoLE R] :
    Rel.arr R (Rel.arr R PropImp) (· ≤ ·) (· ≤ ·) := RelMonoLE.monoLE

theorem rel_le_neg {A : Type u} {B : Type v} [LE A] [LE B] {R : Rel A B} [RelReflectLE R] :
    Rel.arr R (Rel.arr R PropRevImp) (· ≤ ·) (· ≤ ·) := RelReflectLE.reflectLE

theorem rel_le_bi {A : Type u} {B : Type v} [LE A] [LE B] {R : Rel A B}
    [RelMonoLE R] [RelReflectLE R] :
    Rel.arr R (Rel.arr R PropIff) (· ≤ ·) (· ≤ ·) :=
  fun a₁ b₁ h₁ a₂ b₂ h₂ => ⟨RelMonoLE.monoLE a₁ b₁ h₁ a₂ b₂ h₂, RelReflectLE.reflectLE a₁ b₁ h₁ a₂ b₂ h₂⟩

theorem rel_lt_pos {A : Type u} {B : Type v} [LT A] [LT B] {R : Rel A B} [RelMonoLT R] :
    Rel.arr R (Rel.arr R PropImp) (· < ·) (· < ·) := RelMonoLT.monoLT

theorem rel_lt_neg {A : Type u} {B : Type v} [LT A] [LT B] {R : Rel A B} [RelReflectLT R] :
    Rel.arr R (Rel.arr R PropRevImp) (· < ·) (· < ·) := RelReflectLT.reflectLT

theorem rel_lt_bi {A : Type u} {B : Type v} [LT A] [LT B] {R : Rel A B}
    [RelMonoLT R] [RelReflectLT R] :
    Rel.arr R (Rel.arr R PropIff) (· < ·) (· < ·) :=
  fun a₁ b₁ h₁ a₂ b₂ h₂ => ⟨RelMonoLT.monoLT a₁ b₁ h₁ a₂ b₂ h₂, RelReflectLT.reflectLT a₁ b₁ h₁ a₂ b₂ h₂⟩

/-! ### Asymmetric Quantifier Transfer Theorems -/

/-- Universal quantifier transfer (`∀ a, P a → ∀ b, Q b`), requiring only `RightTotal R`. -/
theorem transfer_forall {A : Sort u} {B : Sort v} {R : Rel A B} [RightTotal R]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropImp P Q) :
    PropImp (∀ a, P a) (∀ b, Q b) := by
  intro hA b
  obtain ⟨a, hab⟩ := RightTotal.rightTotal (R := R) b
  exact hPQ a b hab (hA a)

/-- Contravariant universal quantifier transfer, requiring only `LeftTotal R`. -/
theorem transfer_forall_rev {A : Sort u} {B : Sort v} {R : Rel A B} [LeftTotal R]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropRevImp P Q) :
    PropRevImp (∀ a, P a) (∀ b, Q b) := by
  intro hB a
  obtain ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
  exact hPQ a b hab (hB b)

/-- Bidirectional universal quantifier transfer (`LeftTotal` + `RightTotal`). -/
theorem transfer_forall_iff {A : Sort u} {B : Sort v} {R : Rel A B}
    [LeftTotal R] [RightTotal R]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropIff P Q) :
    PropIff (∀ a, P a) (∀ b, Q b) :=
  ⟨transfer_forall (fun a b hab => (hPQ a b hab).mp),
   transfer_forall_rev (fun a b hab => (hPQ a b hab).mpr)⟩

/-- Domain-guarded universal quantifier transfer: injects the concrete validity guard
`Valid b →` automatically when transporting an abstract `∀ a, P a` theorem onto a partial
concrete representation (`DomainRightTotal R Valid`, NO `RightTotal` or isomorphism required!). -/
theorem transfer_forall_domain {A : Sort u} {B : Sort v} {R : Rel A B} {Valid : B → Prop}
    [DomainRightTotal R Valid] {P : A → Prop} {Q : B → Prop}
    (hPQ : Rel.arr R PropImp P Q) :
    PropImp (∀ a, P a) (∀ b, Valid b → Q b) := by
  intro hA b hValid
  obtain ⟨a, hab⟩ := DomainRightTotal.domainRightTotal (R := R) (Valid := Valid) b hValid
  exact hPQ a b hab (hA a)

/-- Contravariant domain-guarded universal transfer (when concrete theorem is guarded by `Valid`). -/
theorem transfer_forall_domain_rev {A : Sort u} {B : Sort v} {R : Rel A B} {Valid : B → Prop}
    [LeftTotal R] [RelImpliesValid R Valid] {P : A → Prop} {Q : B → Prop}
    (hPQ : Rel.arr R PropRevImp P Q) :
    PropRevImp (∀ a, P a) (∀ b, Valid b → Q b) := by
  intro hB a
  obtain ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
  exact hPQ a b hab (hB b (RelImpliesValid.relImpliesValid hab))

/-- Bidirectional domain-guarded universal transfer. -/
theorem transfer_forall_domain_iff {A : Sort u} {B : Sort v} {R : Rel A B} {Valid : B → Prop}
    [LeftTotal R] [DomainRightTotal R Valid] [RelImpliesValid R Valid]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropIff P Q) :
    PropIff (∀ a, P a) (∀ b, Valid b → Q b) :=
  ⟨transfer_forall_domain (fun a b hab => (hPQ a b hab).mp),
   transfer_forall_domain_rev (fun a b hab => (hPQ a b hab).mpr)⟩

/-- Left-domain-guarded contravariant universal transfer. -/
theorem transfer_forall_left_domain_rev {A : Sort u} {B : Sort v} {R : Rel A B} {ValidA : A → Prop}
    [DomainLeftTotal R ValidA] {P : A → Prop} {Q : B → Prop}
    (hPQ : Rel.arr R PropRevImp P Q) :
    PropRevImp (∀ a, ValidA a → P a) (∀ b, Q b) := by
  intro hB a hValidA
  obtain ⟨b, hab⟩ := DomainLeftTotal.domainLeftTotal (R := R) (ValidA := ValidA) a hValidA
  exact hPQ a b hab (hB b)

/-- Existential quantifier transfer (`∃ a, P a → ∃ b, Q b`), requiring only `LeftTotal R`. -/
theorem transfer_exists {A : Sort u} {B : Sort v} {R : Rel A B} [LeftTotal R]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropImp P Q) :
    PropImp (∃ a, P a) (∃ b, Q b) := by
  intro ⟨a, hPa⟩
  obtain ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
  exact ⟨b, hPQ a b hab hPa⟩

/-- Existential quantifier transfer injecting concrete validity `Valid b ∧ Q b`. -/
theorem transfer_exists_with_valid {A : Sort u} {B : Sort v} {R : Rel A B} {Valid : B → Prop}
    [LeftTotal R] [RelImpliesValid R Valid] {P : A → Prop} {Q : B → Prop}
    (hPQ : Rel.arr R PropImp P Q) :
    PropImp (∃ a, P a) (∃ b, Valid b ∧ Q b) := by
  intro ⟨a, hPa⟩
  obtain ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
  exact ⟨b, RelImpliesValid.relImpliesValid hab, hPQ a b hab hPa⟩

/-- Contravariant existential quantifier transfer, requiring only `RightTotal R`. -/
theorem transfer_exists_rev {A : Sort u} {B : Sort v} {R : Rel A B} [RightTotal R]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropRevImp P Q) :
    PropRevImp (∃ a, P a) (∃ b, Q b) := by
  intro ⟨b, hQb⟩
  obtain ⟨a, hab⟩ := RightTotal.rightTotal (R := R) b
  exact ⟨a, hPQ a b hab hQb⟩

/-- Contravariant domain-guarded existential transfer. -/
theorem transfer_exists_domain_rev {A : Sort u} {B : Sort v} {R : Rel A B} {Valid : B → Prop}
    [DomainRightTotal R Valid] {P : A → Prop} {Q : B → Prop}
    (hPQ : Rel.arr R PropRevImp P Q) :
    PropRevImp (∃ a, P a) (∃ b, Valid b ∧ Q b) := by
  intro ⟨b, hValid, hQb⟩
  obtain ⟨a, hab⟩ := DomainRightTotal.domainRightTotal (R := R) (Valid := Valid) b hValid
  exact ⟨a, hPQ a b hab hQb⟩

/-- Bidirectional existential quantifier transfer. -/
theorem transfer_exists_iff {A : Sort u} {B : Sort v} {R : Rel A B}
    [LeftTotal R] [RightTotal R]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropIff P Q) :
    PropIff (∃ a, P a) (∃ b, Q b) :=
  ⟨transfer_exists (fun a b hab => (hPQ a b hab).mp),
   transfer_exists_rev (fun a b hab => (hPQ a b hab).mpr)⟩

/-- Bidirectional domain-guarded existential transfer. -/
theorem transfer_exists_domain_iff {A : Sort u} {B : Sort v} {R : Rel A B} {Valid : B → Prop}
    [LeftTotal R] [DomainRightTotal R Valid] [RelImpliesValid R Valid]
    {P : A → Prop} {Q : B → Prop} (hPQ : Rel.arr R PropIff P Q) :
    PropIff (∃ a, P a) (∃ b, Valid b ∧ Q b) :=
  ⟨transfer_exists_with_valid (fun a b hab => (hPQ a b hab).mp),
   transfer_exists_domain_rev (fun a b hab => (hPQ a b hab).mpr)⟩

/-! ## Section 5: Container Relators & Compositional Grade Preservation -/

/-- List relator (pointwise `R` across equal-length lists; `List.Forall2`). -/
inductive ListRel {A : Type u} {B : Type v} (R : Rel A B) : List A → List B → Prop where
  | nil : ListRel R [] []
  | cons {a : A} {b : B} {as : List A} {bs : List B} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Array relator via underlying list elements. -/
def ArrayRel {A : Type u} {B : Type v} (R : Rel A B) : Rel (Array A) (Array B) :=
  fun xs ys => ListRel R xs.toList ys.toList

/-- Option relator. -/
inductive OptionRel {A : Type u} {B : Type v} (R : Rel A B) : Option A → Option B → Prop where
  | none : OptionRel R none none
  | some {a : A} {b : B} : R a b → OptionRel R (some a) (some b)

/-- Except relator. -/
inductive ExceptRel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    (RE : Rel E₁ E₂) (RA : Rel A₁ A₂) : Except E₁ A₁ → Except E₂ A₂ → Prop where
  | error {e₁ : E₁} {e₂ : E₂} : RE e₁ e₂ → ExceptRel RE RA (.error e₁) (.error e₂)
  | ok {a₁ : A₁} {a₂ : A₂} : RA a₁ a₂ → ExceptRel RE RA (.ok a₁) (.ok a₂)

/-- Product relator. -/
def ProdRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    (R₁ : Rel A₁ B₁) (R₂ : Rel A₂ B₂) : Rel (A₁ × A₂) (B₁ × B₂) :=
  fun p q => R₁ p.1 q.1 ∧ R₂ p.2 q.2

/-- Sum relator. -/
inductive SumRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    (R₁ : Rel A₁ B₁) (R₂ : Rel A₂ B₂) : A₁ ⊕ A₂ → B₁ ⊕ B₂ → Prop where
  | inl {a₁ : A₁} {b₁ : B₁} : R₁ a₁ b₁ → SumRel R₁ R₂ (.inl a₁) (.inl b₁)
  | inr {a₂ : A₂} {b₂ : B₂} : R₂ a₂ b₂ → SumRel R₁ R₂ (.inr a₂) (.inr b₂)

/-- Subtype relator: relates subtypes via their underlying values. -/
def SubtypeRel {A : Type u} {B : Type v} {PA : A → Prop} {PB : B → Prop}
    (R : Rel A B) : Rel { a : A // PA a } { b : B // PB b } :=
  fun x y => R x.val y.val

/-! ### ListRel Grade Instances -/

instance instLeftTotalListRel {A : Type u} {B : Type v} {R : Rel A B} [LeftTotal R] :
    LeftTotal (ListRel R) where
  leftTotal xs := by
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons a as ih =>
      obtain ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
      obtain ⟨bs, habs⟩ := ih
      exact ⟨b :: bs, .cons hab habs⟩

instance instRightTotalListRel {A : Type u} {B : Type v} {R : Rel A B} [RightTotal R] :
    RightTotal (ListRel R) where
  rightTotal ys := by
    induction ys with
    | nil => exact ⟨[], .nil⟩
    | cons b bs ih =>
      obtain ⟨a, hab⟩ := RightTotal.rightTotal (R := R) b
      obtain ⟨as, habs⟩ := ih
      exact ⟨a :: as, .cons hab habs⟩

instance instLeftUniqueListRel {A : Type u} {B : Type v} {R : Rel A B} [LeftUnique R] :
    LeftUnique (ListRel R) where
  leftUnique := by
    intro a₁ a₂ b h₁ h₂
    induction h₁ generalizing a₂ with
    | nil => cases h₂; rfl
    | cons hab _ ih =>
      cases h₂ with
      | cons hab' htl' =>
        rw [LeftUnique.leftUnique hab hab', ih htl']

instance instRightUniqueListRel {A : Type u} {B : Type v} {R : Rel A B} [RightUnique R] :
    RightUnique (ListRel R) where
  rightUnique := by
    intro a b₁ b₂ h₁ h₂
    induction h₁ generalizing b₂ with
    | nil => cases h₂; rfl
    | cons hab _ ih =>
      cases h₂ with
      | cons hab' htl' =>
        rw [RightUnique.rightUnique hab hab', ih htl']

instance instDomainRightTotalListRel {A : Type u} {B : Type v} {R : Rel A B} {Valid : B → Prop}
    [DomainRightTotal R Valid] :
    DomainRightTotal (ListRel R) (fun bs => ∀ b ∈ bs, Valid b) where
  domainRightTotal bs hValid := by
    induction bs with
    | nil => exact ⟨[], .nil⟩
    | cons b bs ih =>
      obtain ⟨a, hab⟩ := DomainRightTotal.domainRightTotal (R := R) b (hValid b (by simp))
      obtain ⟨as, habs⟩ := ih (fun x hx => hValid x (by simp [hx]))
      exact ⟨a :: as, .cons hab habs⟩

instance instRelImpliesValidListRel {A : Type u} {B : Type v} {R : Rel A B} {Valid : B → Prop}
    [RelImpliesValid R Valid] :
    RelImpliesValid (ListRel R) (fun bs => ∀ b ∈ bs, Valid b) where
  relImpliesValid := by
    intro as bs h
    induction h with
    | nil => intro _ hb; cases hb
    | cons hab _ ih =>
      intro x hx
      cases hx with
      | head => exact RelImpliesValid.relImpliesValid hab
      | tail _ hmem => exact ih x hmem

/-! ### ArrayRel Grade Instances -/

instance instLeftTotalArrayRel {A : Type u} {B : Type v} {R : Rel A B} [LeftTotal R] :
    LeftTotal (ArrayRel R) where
  leftTotal xs := by
    obtain ⟨ys, h⟩ := LeftTotal.leftTotal (R := ListRel R) xs.toList
    exact ⟨ys.toArray, by simpa [ArrayRel] using h⟩

instance instRightTotalArrayRel {A : Type u} {B : Type v} {R : Rel A B} [RightTotal R] :
    RightTotal (ArrayRel R) where
  rightTotal ys := by
    obtain ⟨xs, h⟩ := RightTotal.rightTotal (R := ListRel R) ys.toList
    exact ⟨xs.toArray, by simpa [ArrayRel] using h⟩

instance instLeftUniqueArrayRel {A : Type u} {B : Type v} {R : Rel A B} [LeftUnique R] :
    LeftUnique (ArrayRel R) where
  leftUnique a₁ a₂ b h₁ h₂ := by
    have h := LeftUnique.leftUnique (R := ListRel R) h₁ h₂
    cases a₁; cases a₂; simpa using h

instance instRightUniqueArrayRel {A : Type u} {B : Type v} {R : Rel A B} [RightUnique R] :
    RightUnique (ArrayRel R) where
  rightUnique a b₁ b₂ h₁ h₂ := by
    have h := RightUnique.rightUnique (R := ListRel R) h₁ h₂
    cases b₁; cases b₂; simpa using h

instance instDomainRightTotalArrayRel {A : Type u} {B : Type v} {R : Rel A B} {Valid : B → Prop}
    [DomainRightTotal R Valid] :
    DomainRightTotal (ArrayRel R) (fun ys => ∀ y ∈ ys.toList, Valid y) where
  domainRightTotal ys hValid := by
    obtain ⟨xs, h⟩ := DomainRightTotal.domainRightTotal (R := ListRel R)
      (Valid := fun bs => ∀ b ∈ bs, Valid b) ys.toList hValid
    exact ⟨xs.toArray, by simpa [ArrayRel] using h⟩

/-! ### OptionRel Grade Instances -/

instance instLeftTotalOptionRel {A : Type u} {B : Type v} {R : Rel A B} [LeftTotal R] :
    LeftTotal (OptionRel R) where
  leftTotal
    | none => ⟨none, .none⟩
    | some a =>
      let ⟨b, hab⟩ := LeftTotal.leftTotal (R := R) a
      ⟨some b, .some hab⟩

instance instRightTotalOptionRel {A : Type u} {B : Type v} {R : Rel A B} [RightTotal R] :
    RightTotal (OptionRel R) where
  rightTotal
    | none => ⟨none, .none⟩
    | some b =>
      let ⟨a, hab⟩ := RightTotal.rightTotal (R := R) b
      ⟨some a, .some hab⟩

instance instLeftUniqueOptionRel {A : Type u} {B : Type v} {R : Rel A B} [LeftUnique R] :
    LeftUnique (OptionRel R) where
  leftUnique
    | _, _, _, .none, .none => rfl
    | _, _, _, .some r₁, .some r₂ => congrArg some (LeftUnique.leftUnique (R := R) r₁ r₂)

instance instRightUniqueOptionRel {A : Type u} {B : Type v} {R : Rel A B} [RightUnique R] :
    RightUnique (OptionRel R) where
  rightUnique
    | _, _, _, .none, .none => rfl
    | _, _, _, .some r₁, .some r₂ => congrArg some (RightUnique.rightUnique (R := R) r₁ r₂)

instance instDomainRightTotalOptionRel {A : Type u} {B : Type v} {R : Rel A B} {Valid : B → Prop}
    [DomainRightTotal R Valid] :
    DomainRightTotal (OptionRel R) (fun o => ∀ b, o = some b → Valid b) where
  domainRightTotal
    | none, _ => ⟨none, .none⟩
    | some b, hValid =>
      let ⟨a, hab⟩ := DomainRightTotal.domainRightTotal (R := R) b (hValid b rfl)
      ⟨some a, .some hab⟩

/-! ### ExceptRel Grade Instances -/

instance instLeftTotalExceptRel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} [LeftTotal RE] [LeftTotal RA] :
    LeftTotal (ExceptRel RE RA) where
  leftTotal
    | .error e₁ => let ⟨e₂, h⟩ := LeftTotal.leftTotal (R := RE) e₁; ⟨.error e₂, .error h⟩
    | .ok a₁ => let ⟨a₂, h⟩ := LeftTotal.leftTotal (R := RA) a₁; ⟨.ok a₂, .ok h⟩

instance instRightTotalExceptRel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} [RightTotal RE] [RightTotal RA] :
    RightTotal (ExceptRel RE RA) where
  rightTotal
    | .error e₂ => let ⟨e₁, h⟩ := RightTotal.rightTotal (R := RE) e₂; ⟨.error e₁, .error h⟩
    | .ok a₂ => let ⟨a₁, h⟩ := RightTotal.rightTotal (R := RA) a₂; ⟨.ok a₁, .ok h⟩

instance instLeftUniqueExceptRel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} [LeftUnique RE] [LeftUnique RA] :
    LeftUnique (ExceptRel RE RA) where
  leftUnique
    | _, _, _, .error r₁, .error r₂ => congrArg Except.error (LeftUnique.leftUnique (R := RE) r₁ r₂)
    | _, _, _, .ok r₁, .ok r₂ => congrArg Except.ok (LeftUnique.leftUnique (R := RA) r₁ r₂)

instance instRightUniqueExceptRel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} [RightUnique RE] [RightUnique RA] :
    RightUnique (ExceptRel RE RA) where
  rightUnique
    | _, _, _, .error r₁, .error r₂ => congrArg Except.error (RightUnique.rightUnique (R := RE) r₁ r₂)
    | _, _, _, .ok r₁, .ok r₂ => congrArg Except.ok (RightUnique.rightUnique (R := RA) r₁ r₂)

instance instDomainRightTotalExceptRel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} {VE : E₂ → Prop} {VA : A₂ → Prop}
    [DomainRightTotal RE VE] [DomainRightTotal RA VA] :
    DomainRightTotal (ExceptRel RE RA)
      (fun x => match x with | .error e => VE e | .ok a => VA a) where
  domainRightTotal
    | .error e₂, h =>
      let ⟨e₁, he⟩ := DomainRightTotal.domainRightTotal (R := RE) e₂ h
      ⟨.error e₁, .error he⟩
    | .ok a₂, h =>
      let ⟨a₁, ha⟩ := DomainRightTotal.domainRightTotal (R := RA) a₂ h
      ⟨.ok a₁, .ok ha⟩

/-! ### ProdRel, SumRel, SubtypeRel Grade Instances -/

instance instLeftTotalProdRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [LeftTotal R₁] [LeftTotal R₂] :
    LeftTotal (ProdRel R₁ R₂) where
  leftTotal p :=
    let ⟨b₁, h₁⟩ := LeftTotal.leftTotal (R := R₁) p.1
    let ⟨b₂, h₂⟩ := LeftTotal.leftTotal (R := R₂) p.2
    ⟨(b₁, b₂), h₁, h₂⟩

instance instRightTotalProdRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [RightTotal R₁] [RightTotal R₂] :
    RightTotal (ProdRel R₁ R₂) where
  rightTotal q :=
    let ⟨a₁, h₁⟩ := RightTotal.rightTotal (R := R₁) q.1
    let ⟨a₂, h₂⟩ := RightTotal.rightTotal (R := R₂) q.2
    ⟨(a₁, a₂), h₁, h₂⟩

instance instLeftUniqueProdRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [LeftUnique R₁] [LeftUnique R₂] :
    LeftUnique (ProdRel R₁ R₂) where
  leftUnique _ _ _ h₁ h₂ :=
    Prod.ext (LeftUnique.leftUnique h₁.1 h₂.1) (LeftUnique.leftUnique h₁.2 h₂.2)

instance instRightUniqueProdRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [RightUnique R₁] [RightUnique R₂] :
    RightUnique (ProdRel R₁ R₂) where
  rightUnique _ _ _ h₁ h₂ :=
    Prod.ext (RightUnique.rightUnique h₁.1 h₂.1) (RightUnique.rightUnique h₁.2 h₂.2)

instance instDomainRightTotalProdRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} {V₁ : B₁ → Prop} {V₂ : B₂ → Prop}
    [DomainRightTotal R₁ V₁] [DomainRightTotal R₂ V₂] :
    DomainRightTotal (ProdRel R₁ R₂) (fun q => V₁ q.1 ∧ V₂ q.2) where
  domainRightTotal q hq :=
    let ⟨a₁, h₁⟩ := DomainRightTotal.domainRightTotal (R := R₁) q.1 hq.1
    let ⟨a₂, h₂⟩ := DomainRightTotal.domainRightTotal (R := R₂) q.2 hq.2
    ⟨(a₁, a₂), h₁, h₂⟩

instance instLeftTotalSumRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [LeftTotal R₁] [LeftTotal R₂] :
    LeftTotal (SumRel R₁ R₂) where
  leftTotal
    | .inl a₁ => let ⟨b₁, h⟩ := LeftTotal.leftTotal (R := R₁) a₁; ⟨.inl b₁, .inl h⟩
    | .inr a₂ => let ⟨b₂, h⟩ := LeftTotal.leftTotal (R := R₂) a₂; ⟨.inr b₂, .inr h⟩

instance instRightTotalSumRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [RightTotal R₁] [RightTotal R₂] :
    RightTotal (SumRel R₁ R₂) where
  rightTotal
    | .inl b₁ => let ⟨a₁, h⟩ := RightTotal.rightTotal (R := R₁) b₁; ⟨.inl a₁, .inl h⟩
    | .inr b₂ => let ⟨a₂, h⟩ := RightTotal.rightTotal (R := R₂) b₂; ⟨.inr a₂, .inr h⟩

instance instLeftUniqueSumRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [LeftUnique R₁] [LeftUnique R₂] :
    LeftUnique (SumRel R₁ R₂) where
  leftUnique
    | _, _, _, .inl r₁, .inl r₂ => congrArg Sum.inl (LeftUnique.leftUnique (R := R₁) r₁ r₂)
    | _, _, _, .inr r₁, .inr r₂ => congrArg Sum.inr (LeftUnique.leftUnique (R := R₂) r₁ r₂)

instance instRightUniqueSumRel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} [RightUnique R₁] [RightUnique R₂] :
    RightUnique (SumRel R₁ R₂) where
  rightUnique
    | _, _, _, .inl r₁, .inl r₂ => congrArg Sum.inl (RightUnique.rightUnique (R := R₁) r₁ r₂)
    | _, _, _, .inr r₁, .inr r₂ => congrArg Sum.inr (RightUnique.rightUnique (R := R₂) r₁ r₂)

instance instLeftUniqueSubtypeRel {A : Type u} {B : Type v} {PA : A → Prop} {PB : B → Prop}
    {R : Rel A B} [LeftUnique R] : LeftUnique (SubtypeRel (PA := PA) (PB := PB) R) :=
  ⟨fun _ _ _ h₁ h₂ => Subtype.ext (LeftUnique.leftUnique h₁ h₂)⟩

instance instRightUniqueSubtypeRel {A : Type u} {B : Type v} {PA : A → Prop} {PB : B → Prop}
    {R : Rel A B} [RightUnique R] : RightUnique (SubtypeRel (PA := PA) (PB := PB) R) :=
  ⟨fun _ _ _ h₁ h₂ => Subtype.ext (RightUnique.rightUnique h₁ h₂)⟩

/-- Restricting the concrete side to `{ b // Valid b }` upgrades `DomainRightTotal R Valid`
into full `RightTotal`! -/
instance instRightTotalSubtypeOfDomain {A : Type u} {B : Type v} {R : Rel A B} {Valid : B → Prop}
    [DomainRightTotal R Valid] :
    RightTotal (fun (a : A) (b : { b : B // Valid b }) => R a b.val) :=
  ⟨fun ⟨b, hb⟩ => DomainRightTotal.domainRightTotal b hb⟩

/-! ### Container Closures for `PartialGalois` & `PartialGaloisConn` -/

namespace PartialGalois

/-- Structural list decoder corresponding to `List.mapM decode` without tail-acc unfolding noise. -/
def decodeList {A : Type u} {B : Type v} (decode : B → Option A) : List B → Option (List A)
  | [] => some []
  | b :: bs =>
    match decode b, decodeList decode bs with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- List closure of `PartialGalois`. -/
theorem list {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    PartialGalois (ListRel R) (List.map encode) (decodeList decode) where
  encode_rel xs := by
    induction xs with
    | nil => exact .nil
    | cons a as ih => exact .cons (encode_rel (R := R) a) ih
  decode_some_iff xs ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
      | cons b bs =>
        simp only [decodeList]
        cases decode b <;> cases decodeList decode bs <;>
          exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | cons a as ih =>
      cases ys with
      | nil =>
        simp only [decodeList]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | cons b bs =>
        simp only [decodeList]
        cases hd : decode b with
        | none =>
          constructor
          · intro h; cases h
          · intro h; cases h with
            | cons hab _ =>
              have := (decode_some_iff (R := R) a b).mpr hab
              rw [hd] at this; cases this
        | some a' =>
          cases htl : decodeList decode bs with
          | none =>
            constructor
            · intro h; cases h
            · intro h; cases h with
              | cons _ habs =>
                have := (ih bs).mpr habs
                rw [htl] at this; cases this
          | some as' =>
            constructor
            · intro h
              have hcons : a' :: as' = a :: as := Option.some.inj h
              cases hcons
              exact .cons ((decode_some_iff (R := R) a b).mp hd) ((ih bs).mp htl)
            · intro h
              cases h with
              | cons hab habs =>
                have ha' : a' = a := Option.some.inj (hd.symm.trans ((decode_some_iff (R := R) a b).mpr hab))
                have has' : as' = as := Option.some.inj (htl.symm.trans ((ih bs).mpr habs))
                subst ha'; subst has'; rfl

/-- Option closure of `PartialGalois`. -/
theorem option {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    PartialGalois (OptionRel R) (Option.map encode)
      (fun o => match o with | none => some none | some b => (decode b).map some) where
  encode_rel
    | none => .none
    | some a => .some (encode_rel (R := R) a)
  decode_some_iff o₁ o₂ := by
    cases o₁ <;> cases o₂
    · exact ⟨fun _ => .none, fun _ => rfl⟩
    · rename_i b
      dsimp only
      cases hd : decode b with
      | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | some a' => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · rename_i a b
      dsimp only
      cases hd : decode b with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h with
          | some hab =>
            have := (decode_some_iff (R := R) a b).mpr hab
            rw [hd] at this; cases this
      | some a' =>
        simp only [Option.map_some, Option.some.injEq]
        constructor
        · intro heq; subst heq; exact .some ((decode_some_iff (R := R) a' b).mp hd)
        · intro h; cases h with
          | some hab =>
            exact Option.some.inj (hd.symm.trans ((decode_some_iff (R := R) a b).mpr hab))

/-- Product closure of `PartialGalois`. -/
theorem prod {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂}
    {e₁ : A₁ → B₁} {d₁ : B₁ → Option A₁} {e₂ : A₂ → B₂} {d₂ : B₂ → Option A₂}
    [PartialGalois R₁ e₁ d₁] [PartialGalois R₂ e₂ d₂] :
    PartialGalois (ProdRel R₁ R₂) (Prod.map e₁ e₂)
      (fun q => match d₁ q.1, d₂ q.2 with | some a₁, some a₂ => some (a₁, a₂) | _, _ => none) where
  encode_rel p := ⟨encode_rel (R := R₁) p.1, encode_rel (R := R₂) p.2⟩
  decode_some_iff p q := by
    cases p with | mk a₁ a₂ =>
    cases q with | mk b₁ b₂ =>
    dsimp only [ProdRel]
    cases h₁ : d₁ b₁ <;> cases h₂ : d₂ b₂
    · exact ⟨fun h => (by cases h), fun ⟨hr₁, _⟩ => (by
        have := (decode_some_iff (R := R₁) a₁ b₁).mpr hr₁; rw [h₁] at this; cases this)⟩
    · exact ⟨fun h => (by cases h), fun ⟨hr₁, _⟩ => (by
        have := (decode_some_iff (R := R₁) a₁ b₁).mpr hr₁; rw [h₁] at this; cases this)⟩
    · exact ⟨fun h => (by cases h), fun ⟨_, hr₂⟩ => (by
        have := (decode_some_iff (R := R₂) a₂ b₂).mpr hr₂; rw [h₂] at this; cases this)⟩
    · rename_i a₁' a₂'
      constructor
      · intro heq
        have hpair := Option.some.inj heq
        cases hpair
        exact ⟨(decode_some_iff (R := R₁) a₁ b₁).mp h₁, (decode_some_iff (R := R₂) a₂ b₂).mp h₂⟩
      · intro ⟨hr₁, hr₂⟩
        have e₁ := Option.some.inj (h₁.symm.trans ((decode_some_iff (R := R₁) a₁ b₁).mpr hr₁))
        have e₂ := Option.some.inj (h₂.symm.trans ((decode_some_iff (R := R₂) a₂ b₂).mpr hr₂))
        subst e₁; subst e₂; rfl

/-- Array closure of `PartialGalois`. -/
theorem array {A : Type u} {B : Type v} {R : Rel A B}
    {encode : A → B} {decode : B → Option A} [PartialGalois R encode decode] :
    PartialGalois (ArrayRel R) (Array.map encode)
      (fun ys => (decodeList decode ys.toList).map List.toArray) where
  encode_rel xs := by
    have h := (PartialGalois.list (R := R)).encode_rel xs.toList
    simpa [ArrayRel] using h
  decode_some_iff xs ys := by
    have h := (PartialGalois.list (R := R)).decode_some_iff xs.toList ys.toList
    cases hmap : decodeList decode ys.toList with
    | none =>
      simp only [Option.map_none, ArrayRel]
      exact ⟨fun heq => (by cases heq), fun hr => (by
        have := h.mpr hr; rw [hmap] at this; cases this)⟩
    | some as =>
      simp only [Option.map_some, Option.some.injEq, ArrayRel]
      constructor
      · intro heq
        subst heq
        exact h.mp (by simpa using hmap)
      · intro hr
        have has : as = xs.toList := Option.some.inj (hmap.symm.trans (h.mpr hr))
        subst has
        exact Array.toArray_toList

end PartialGalois

/-- Kappelmann list closure for `PartialGaloisConn`. -/
theorem PartialGaloisConn.list {A : Type u} {B : Type v}
    {L : Rel A A} {R : Rel B B} {l : A → B} {r : B → A}
    (h : PartialGaloisConn L R l r) :
    PartialGaloisConn (ListRel L) (ListRel R) (List.map l) (List.map r) where
  galoisProp xs ys hdom hcod := by
    obtain ⟨xs', hxs'⟩ := hdom
    obtain ⟨ys', hys'⟩ := hcod
    induction xs generalizing ys xs' ys' with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
      | cons _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | cons a as ih =>
      cases ys with
      | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | cons b bs =>
        cases hxs' with | cons ha has =>
        cases hys' with | cons hb hbs =>
        constructor
        · intro hrel
          cases hrel with | cons h1 h2 =>
          exact .cons ((h.galoisProp a b ⟨_, ha⟩ ⟨_, hb⟩).mp h1)
            ((ih bs _ has _ hbs).mp h2)
        · intro hrel
          cases hrel with | cons h1 h2 =>
          exact .cons ((h.galoisProp a b ⟨_, ha⟩ ⟨_, hb⟩).mpr h1)
            ((ih bs _ has _ hbs).mpr h2)
  monoL xs₁ xs₂ hxs := by
    induction hxs with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (h.monoL _ _ ha) ih
  monoR ys₁ ys₂ hys := by
    induction hys with
    | nil => exact .nil
    | cons hb _ ih => exact .cons (h.monoR _ _ hb) ih

/-- Kappelmann product closure for `PartialGaloisConn`. -/
theorem PartialGaloisConn.prod {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {L₁ : Rel A₁ A₁} {R₁ : Rel B₁ B₁} {L₂ : Rel A₂ A₂} {R₂ : Rel B₂ B₂}
    {l₁ : A₁ → B₁} {r₁ : B₁ → A₁} {l₂ : A₂ → B₂} {r₂ : B₂ → A₂}
    (h₁ : PartialGaloisConn L₁ R₁ l₁ r₁) (h₂ : PartialGaloisConn L₂ R₂ l₂ r₂) :
    PartialGaloisConn (ProdRel L₁ L₂) (ProdRel R₁ R₂) (Prod.map l₁ l₂) (Prod.map r₁ r₂) where
  galoisProp := fun p q ⟨p', hp'⟩ ⟨q', hq'⟩ =>
    and_congr
      (h₁.galoisProp p.1 q.1 ⟨p'.1, hp'.1⟩ ⟨q'.1, hq'.1⟩)
      (h₂.galoisProp p.2 q.2 ⟨p'.2, hp'.2⟩ ⟨q'.2, hq'.2⟩)
  monoL _ _ hp := ⟨h₁.monoL _ _ hp.1, h₂.monoL _ _ hp.2⟩
  monoR _ _ hq := ⟨h₁.monoR _ _ hq.1, h₂.monoR _ _ hq.2⟩

/-! ### Standard Container Parametricity Lemmas -/

theorem list_nil_rel {A : Type u} {B : Type v} {R : Rel A B} :
    ListRel R [] [] := .nil

theorem list_cons_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr R (Rel.arr (ListRel R) (ListRel R)) List.cons List.cons :=
  fun _ _ hab _ _ habs => .cons hab habs

theorem list_append_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ListRel R) (Rel.arr (ListRel R) (ListRel R)) List.append List.append := by
  intro xs₁ ys₁ h₁ xs₂ ys₂ h₂
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

theorem list_length_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ListRel R) Eq (@List.length A) (@List.length B) := by
  intro xs ys h
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem list_map_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr (Rel.arr R₁ R₂) (Rel.arr (ListRel R₁) (ListRel R₂)) List.map List.map := by
  intro f g hfg xs ys hxs
  induction hxs with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

theorem list_foldl_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr (Rel.arr R₂ (Rel.arr R₁ R₂)) (Rel.arr R₂ (Rel.arr (ListRel R₁) R₂))
      List.foldl List.foldl := by
  intro f g hfg init₁ init₂ hinit xs ys hxs
  induction hxs generalizing init₁ init₂ with
  | nil => exact hinit
  | cons hab _ ih => exact ih _ _ (hfg _ _ hinit _ _ hab)

theorem list_foldr_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr (Rel.arr R₁ (Rel.arr R₂ R₂)) (Rel.arr R₂ (Rel.arr (ListRel R₁) R₂))
      List.foldr List.foldr := by
  intro f g hfg init₁ init₂ hinit xs ys hxs
  induction hxs with
  | nil => exact hinit
  | cons hab _ ih => exact hfg _ _ hab _ _ ih

theorem list_reverse_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ListRel R) (ListRel R) List.reverse List.reverse := by
  intro xs ys h
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simpa [List.reverse_cons] using list_append_rel _ _ ih _ _ (.cons hab .nil)

theorem list_filter_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (Rel.arr R Eq) (Rel.arr (ListRel R) (ListRel R)) List.filter List.filter := by
  intro p q hpq xs ys hxs
  induction hxs with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter]
    rw [hpq _ _ hab]
    split
    · exact .cons hab ih
    · exact ih

theorem list_any_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ListRel R) (Rel.arr (Rel.arr R Eq) Eq) List.any List.any := by
  intro xs ys hxs p q hpq
  induction hxs with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.any_cons, hpq _ _ hab, ih]

theorem list_all_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ListRel R) (Rel.arr (Rel.arr R Eq) Eq) List.all List.all := by
  intro xs ys hxs p q hpq
  induction hxs with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.all_cons, hpq _ _ hab, ih]

theorem array_size_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ArrayRel R) Eq (@Array.size A) (@Array.size B) :=
  fun _ _ h => list_length_rel _ _ h

theorem array_toList_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ArrayRel R) (ListRel R) Array.toList Array.toList :=
  fun _ _ h => h

theorem list_toArray_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ListRel R) (ArrayRel R) List.toArray List.toArray :=
  fun _ _ h => by simpa [ArrayRel] using h

theorem array_push_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (ArrayRel R) (Rel.arr R (ArrayRel R)) Array.push Array.push :=
  fun xs ys hxy a b hab => by
    simp only [ArrayRel, Array.toList_push]
    exact list_append_rel _ _ hxy _ _ (.cons hab .nil)

theorem option_none_rel {A : Type u} {B : Type v} {R : Rel A B} :
    OptionRel R none none := .none

theorem option_some_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr R (OptionRel R) Option.some Option.some :=
  fun _ _ h => .some h

theorem option_map_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr (Rel.arr R₁ R₂) (Rel.arr (OptionRel R₁) (OptionRel R₂)) Option.map Option.map := by
  intro f g hfg o₁ o₂ ho
  cases ho with
  | none => exact .none
  | some h => exact .some (hfg _ _ h)

theorem option_isSome_rel {A : Type u} {B : Type v} {R : Rel A B} :
    Rel.arr (OptionRel R) Eq (@Option.isSome A) (@Option.isSome B) := by
  intro o₁ o₂ ho
  cases ho <;> rfl

theorem prod_mk_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr R₁ (Rel.arr R₂ (ProdRel R₁ R₂)) Prod.mk Prod.mk :=
  fun _ _ h₁ _ _ h₂ => ⟨h₁, h₂⟩

theorem prod_fst_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr (ProdRel R₁ R₂) R₁ Prod.fst Prod.fst :=
  fun _ _ h => h.1

theorem prod_snd_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr (ProdRel R₁ R₂) R₂ Prod.snd Prod.snd :=
  fun _ _ h => h.2

theorem prod_map_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {A₃ : Type u} {B₃ : Type v} {A₄ : Type w} {B₄ : Type w}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} {R₃ : Rel A₃ B₃} {R₄ : Rel A₄ B₄} :
    Rel.arr (Rel.arr R₁ R₃) (Rel.arr (Rel.arr R₂ R₄) (Rel.arr (ProdRel R₁ R₂) (ProdRel R₃ R₄)))
      Prod.map Prod.map :=
  fun _ _ h₁ _ _ h₂ _ _ hpq => ⟨h₁ _ _ hpq.1, h₂ _ _ hpq.2⟩

theorem except_ok_rel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} :
    Rel.arr RA (ExceptRel RE RA) Except.ok Except.ok :=
  fun _ _ h => .ok h

theorem except_error_rel {E₁ : Type u₁} {E₂ : Type v₁} {A₁ : Type u₂} {A₂ : Type v₂}
    {RE : Rel E₁ E₂} {RA : Rel A₁ A₂} :
    Rel.arr RE (ExceptRel RE RA) Except.error Except.error :=
  fun _ _ h => .error h

theorem sum_inl_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr R₁ (SumRel R₁ R₂) Sum.inl Sum.inl :=
  fun _ _ h => .inl h

theorem sum_inr_rel {A₁ : Type u₁} {B₁ : Type v₁} {A₂ : Type u₂} {B₂ : Type v₂}
    {R₁ : Rel A₁ B₁} {R₂ : Rel A₂ B₂} :
    Rel.arr R₂ (SumRel R₁ R₂) Sum.inr Sum.inr :=
  fun _ _ h => .inr h

end

/-! ## Section 6: `@[parametric]` Registry & `MetaM` Type-Directed Proof Synthesizer -/

public meta section MetaSynthesizer
open Lean Meta Elab Command Tactic

/-- An entry in the `@[parametric]` lemma database, indexed by head constants of the
abstract and concrete terms it relates. -/
structure ParametricEntry where
  declName : Name
  absHead? : Option Name
  concHead? : Option Name
  deriving Inhabited, BEq

/-- Scoped environment extension storing registered `@[parametric]` leaf bridges. -/
initialize parametricExt : SimpleScopedEnvExtension ParametricEntry (Array ParametricEntry) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr e => if arr.contains e then arr else arr.push e
  }

/-- Scoped environment extension storing registered `@[parametric_rel]` base relations. -/
initialize parametricRelExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr n => if arr.contains n then arr else arr.push n
  }

/-- Built-in standard container parametricity lemmas (always available even without explicit tags). -/
def builtinParametricDecls : Array ParametricEntry := #[
  { declName := ``list_nil_rel,     absHead? := some ``List.nil,     concHead? := some ``List.nil },
  { declName := ``list_cons_rel,    absHead? := some ``List.cons,    concHead? := some ``List.cons },
  { declName := ``list_append_rel,  absHead? := some ``List.append,  concHead? := some ``List.append },
  { declName := ``list_length_rel,  absHead? := some ``List.length,  concHead? := some ``List.length },
  { declName := ``list_map_rel,     absHead? := some ``List.map,     concHead? := some ``List.map },
  { declName := ``list_foldl_rel,   absHead? := some ``List.foldl,   concHead? := some ``List.foldl },
  { declName := ``list_foldr_rel,   absHead? := some ``List.foldr,   concHead? := some ``List.foldr },
  { declName := ``list_reverse_rel, absHead? := some ``List.reverse, concHead? := some ``List.reverse },
  { declName := ``list_filter_rel,  absHead? := some ``List.filter,  concHead? := some ``List.filter },
  { declName := ``list_any_rel,     absHead? := some ``List.any,     concHead? := some ``List.any },
  { declName := ``list_all_rel,     absHead? := some ``List.all,     concHead? := some ``List.all },
  { declName := ``array_size_rel,   absHead? := some ``Array.size,   concHead? := some ``Array.size },
  { declName := ``array_toList_rel, absHead? := some ``Array.toList, concHead? := some ``Array.toList },
  { declName := ``list_toArray_rel, absHead? := some ``List.toArray, concHead? := some ``List.toArray },
  { declName := ``array_push_rel,   absHead? := some ``Array.push,   concHead? := some ``Array.push },
  { declName := ``option_none_rel,  absHead? := some ``Option.none,  concHead? := some ``Option.none },
  { declName := ``option_some_rel,  absHead? := some ``Option.some,  concHead? := some ``Option.some },
  { declName := ``option_map_rel,   absHead? := some ``Option.map,   concHead? := some ``Option.map },
  { declName := ``option_isSome_rel, absHead? := some ``Option.isSome, concHead? := some ``Option.isSome },
  { declName := ``prod_mk_rel,      absHead? := some ``Prod.mk,      concHead? := some ``Prod.mk },
  { declName := ``prod_fst_rel,     absHead? := some ``Prod.fst,     concHead? := some ``Prod.fst },
  { declName := ``prod_snd_rel,     absHead? := some ``Prod.snd,     concHead? := some ``Prod.snd },
  { declName := ``prod_map_rel,     absHead? := some ``Prod.map,     concHead? := some ``Prod.map },
  { declName := ``except_ok_rel,    absHead? := some ``Except.ok,    concHead? := some ``Except.ok },
  { declName := ``except_error_rel, absHead? := some ``Except.error, concHead? := some ``Except.error },
  { declName := ``sum_inl_rel,      absHead? := some ``Sum.inl,      concHead? := some ``Sum.inl },
  { declName := ``sum_inr_rel,      absHead? := some ``Sum.inr,      concHead? := some ``Sum.inr }
]

private def isPropRelApp (e : Expr) : Bool :=
  e.isAppOf ``PropImp || e.isAppOf ``PropRevImp || e.isAppOf ``PropIff || e.isAppOf ``Iff

/-- Peel outer `∀` binders and `Rel.arr` layers from a `@[parametric]` lemma type to inspect
the head constants of its abstract and concrete endpoints. -/
private partial def extractParametricHeads (ty : Expr) : MetaM (Option Name × Option Name) := do
  let ty ← instantiateMVars ty
  if isPropRelApp ty then
    let args := ty.getAppArgs
    if args.size ≥ 2 then
      return (args[args.size - 2]!.getAppFn.constName?, args[args.size - 1]!.getAppFn.constName?)
    else
      return (none, none)
  if ty.isAppOf ``Rel.arr then
    let args := ty.getAppArgs
    -- Rel.arr {A₁ B₁ A₂ B₂} R₁ R₂ f g
    if args.size == 8 then
      return (args[6]!.getAppFn.constName?, args[7]!.getAppFn.constName?)
  match ty with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun fv =>
      extractParametricHeads (b.instantiate1 fv)
  | _ =>
    let args := ty.getAppArgs
    if args.size ≥ 2 then
      return (args[args.size - 2]!.getAppFn.constName?, args[args.size - 1]!.getAppFn.constName?)
    else
      return (none, none)

/-- Register a `@[parametric]` leaf bridge declaration. -/
initialize registerBuiltinAttribute {
  name := `parametric
  descr := "Register a binary parametricity bridge lemma (e.g. `Rel.arr R₁ R₂ op_abs op_conc`) for type-directed proof transfer"
  add := fun declName _ kind => do
    let info ← getConstInfo declName
    let (hAbs?, hConc?) ← MetaM.run' (extractParametricHeads info.type)
    parametricExt.add { declName, absHead? := hAbs?, concHead? := hConc? } kind
}

/-- Register a `@[parametric_rel]` base representation relation `R : Rel A B`. -/
initialize registerBuiltinAttribute {
  name := `parametric_rel
  descr := "Register a base representation relation `R : Rel A B` for `#transport_parametric` / `transport_parametric`"
  add := fun declName _ kind => do
    parametricRelExt.add declName kind
}

/-- A bound variable triple in the parametricity context `Ξ` (Trocq §4.1): `hab : rel a b`. -/
structure RelBind where
  a : Expr
  b : Expr
  rel : Expr
  hab : Expr

/-- A missing leaf bridge discovered during type-directed synthesis, together with its exact
minimal relational bridge type `Rel.arr R₁ ... Rout op_abs op_conc`. -/
structure MissingBridge where
  absOp : Expr
  concOp : Expr
  requiredType : Expr
  suggestedDecl : String
  deriving Inhabited

/-- Outcome of `synthesizeRelTransfer`. -/
inductive SynthResult where
  | ok (proof : Expr) (impProof : Expr)
  | missingBridges (bridges : Array MissingBridge) (detail : String)
  | error (msg : String)

/-- Context for the `MetaM` type-directed synthesizer. -/
structure SynthCtx where
  rels : Array Expr
  extraEntries : Array ParametricEntry := #[]

abbrev SynthM := ReaderT SynthCtx (StateRefT (Array MissingBridge) MetaM)

private def recordMissing (mb : MissingBridge) : SynthM Unit := do
  let arr ← get
  if !arr.any (fun x => x.suggestedDecl == mb.suggestedDecl) then
    set (arr.push mb)

/-- Extract `(A, B)` from a relation expression `R : Rel A B` (`A → B → Prop`). -/
private def relEndpoints? (R : Expr) : MetaM (Option (Expr × Expr)) := do
  let rTy ← whnf (← inferType R)
  match rTy with
  | .forallE _ A body _ =>
    let body' ← whnf body
    match body' with
    | .forallE _ B (.sort .zero) _ =>
      if !B.hasLooseBVars then return some (A, B) else return none
    | _ => return none
  | _ => return none

/-- Synthesize the structural relation `R : Rel A B` between types `A` and `B` using explicit
relations `rels` (checked first, so custom self-relations override `Eq`), container relators,
and finally `@Eq A` when `A` and `B` are definitionally equal. -/
partial def synthTypeRel (A B : Expr) : SynthM Expr := do
  let A ← instantiateMVars A
  let B ← instantiateMVars B
  let ctx ← read
  -- 1. Check explicit / registered base relations (forward and converse)
  for R in ctx.rels do
    if let some (rA, rB) ← relEndpoints? R then
      if (← isDefEq A rA) && (← isDefEq B rB) then
        return R
      if (← isDefEq A rB) && (← isDefEq B rA) then
        return ← mkAppM ``Rel.inv #[R]
  -- 2. Structural container relators
  let Aw ← whnf A
  let Bw ← whnf B
  -- A derived T.rel is a relator factory. Instantiate it afresh at each
  -- occurrence (even two occurrences in one product may have different levels).
  if let some head := Aw.getAppFn.constName? then
    let factory := head ++ `rel
    if Bw.isAppOf head && Aw.getAppNumArgs > 0 && Aw.getAppNumArgs == Bw.getAppNumArgs &&
        ctx.rels.any (·.isConstOf factory) then
      let rs ← Aw.getAppArgs.zipWithM synthTypeRel Bw.getAppArgs
      return ← mkAppM factory rs
  if Aw.isAppOfArity ``List 1 && Bw.isAppOfArity ``List 1 then
    let rElem ← synthTypeRel Aw.appArg! Bw.appArg!
    return ← mkAppM ``ListRel #[rElem]
  if Aw.isAppOfArity ``Array 1 && Bw.isAppOfArity ``Array 1 then
    let rElem ← synthTypeRel Aw.appArg! Bw.appArg!
    return ← mkAppM ``ArrayRel #[rElem]
  if Aw.isAppOfArity ``Option 1 && Bw.isAppOfArity ``Option 1 then
    let rElem ← synthTypeRel Aw.appArg! Bw.appArg!
    return ← mkAppM ``OptionRel #[rElem]
  if Aw.isAppOfArity ``Except 2 && Bw.isAppOfArity ``Except 2 then
    let aArgs := Aw.getAppArgs
    let bArgs := Bw.getAppArgs
    let rE ← synthTypeRel aArgs[0]! bArgs[0]!
    let rA ← synthTypeRel aArgs[1]! bArgs[1]!
    return ← mkAppM ``ExceptRel #[rE, rA]
  if Aw.isAppOfArity ``Prod 2 && Bw.isAppOfArity ``Prod 2 then
    let aArgs := Aw.getAppArgs
    let bArgs := Bw.getAppArgs
    let r1 ← synthTypeRel aArgs[0]! bArgs[0]!
    let r2 ← synthTypeRel aArgs[1]! bArgs[1]!
    return ← mkAppM ``ProdRel #[r1, r2]
  if Aw.isAppOfArity ``Sum 2 && Bw.isAppOfArity ``Sum 2 then
    let aArgs := Aw.getAppArgs
    let bArgs := Bw.getAppArgs
    let r1 ← synthTypeRel aArgs[0]! bArgs[0]!
    let r2 ← synthTypeRel aArgs[1]! bArgs[1]!
    return ← mkAppM ``SumRel #[r1, r2]
  if Aw.isAppOfArity ``Subtype 2 && Bw.isAppOfArity ``Subtype 2 then
    let aArgs := Aw.getAppArgs
    let bArgs := Bw.getAppArgs
    let rBase ← synthTypeRel aArgs[0]! bArgs[0]!
    return ← mkAppOptM ``SubtypeRel #[aArgs[0]!, bArgs[0]!, aArgs[1]!, bArgs[1]!, rBase]
  -- Non-dependent function types
  match Aw, Bw with
  | .forallE _ A₁ A₂ _, .forallE _ B₁ B₂ _ =>
    if !A₂.hasLooseBVars && !B₂.hasLooseBVars then
      if (← isProp A) && (← isProp B) then
        return mkConst ``PropImp
      let r1 ← synthTypeRel A₁ B₁
      let r2 ← synthTypeRel A₂ B₂
      return ← mkAppM ``Rel.arr #[r1, r2]
  | _, _ => pure ()
  -- 3. Identical types relate by `Eq`
  if ← isDefEq A B then
    return ← mkAppOptM ``Eq #[A]
  throwError "cannot synthesize representation relation between `{A}` and `{B}`"

private def mkPropRelConst : Polarity → Expr
  | .pos => mkConst ``PropImp
  | .neg => mkConst ``PropRevImp
  | .bi  => mkConst ``PropIff

private def mkPropRelApp (pol : Polarity) (P Q : Expr) : Expr :=
  mkApp2 (mkPropRelConst pol) P Q

private def mkPropRelRefl (pol : Polarity) (P : Expr) : Expr :=
  match pol with
  | .pos => mkApp (mkConst ``propImp_refl) P
  | .neg => mkApp (mkConst ``propRevImp_refl) P
  | .bi  => mkApp (mkConst ``propIff_refl) P

/-- Check whether `R` is definitionally `@Eq A`. -/
private def isEqRel (R : Expr) : MetaM Bool := do
  let R ← instantiateMVars R
  return R.isAppOfArity ``Eq 1

/-- Peel outer `∀` binders and `Rel.arr` layers from a lemma type into metavariables,
stopping before `PropImp` / `PropRevImp` / `PropIff` / `Iff` so proposition bridges are not
over-unfolded. -/
private partial def peelParametricLemma (e : Expr) (ty : Expr)
    (mvars : Array Expr := #[]) (bis : Array BinderInfo := #[]) :
    MetaM (Expr × Expr × Array Expr × Array BinderInfo) := do
  let ty ← instantiateMVars ty
  if isPropRelApp ty then
    return (e, ty, mvars, bis)
  if ty.isAppOf ``Rel.arr then
    let ty' ← whnfD ty
    return ← peelParametricLemma e ty' mvars bis
  match ty with
  | .forallE _ d b bi =>
    let mv ← mkFreshExprMVar d (kind := if bi.isInstImplicit then .synthetic else .natural)
    peelParametricLemma (mkApp e mv) (b.instantiate1 mv) (mvars.push mv) (bis.push bi)
  | _ =>
    return (e, ty, mvars, bis)

/-- Gather all registered `@[parametric]` entries matching head constants `(hAbs?, hConc?)`. -/
private def lookupParametricEntries (hAbs? hConc? : Option Name) : SynthM (Array ParametricEntry) := do
  let env ← getEnv
  let user := parametricExt.getState env
  let extra := (← read).extraEntries
  let all := user ++ extra ++ builtinParametricDecls
  return all.filter fun entry =>
    (entry.absHead?.isNone || entry.absHead? == hAbs?) &&
    (entry.concHead?.isNone || entry.concHead? == hConc?)

/-- Construct the exact minimal missing relational bridge `Rel.arr R₁ ... Rout f_abs f_conc`
when no `@[parametric]` lemma covers `(t_abs, t_conc)`. -/
private def buildMissingBridge (R : Expr) (t_abs t_conc : Expr) : SynthM MissingBridge := do
  let t_abs ← instantiateMVars t_abs
  let t_conc ← instantiateMVars t_conc
  let fAbs := t_abs.getAppFn
  let fConc := t_conc.getAppFn
  -- Peel a matching suffix only. Specialize implicit parameters and stop at
  -- dependencies, where a nondependent arrow would be ill-typed.
  let mut left := t_abs
  let mut right := t_conc
  let mut rel := R
  while left.isApp && right.isApp do
    let .forallE _ a u bi ← whnf (← inferType left.appFn!) | break
    let .forallE _ b v bj ← whnf (← inferType right.appFn!) | break
    if !bi.isExplicit || !bj.isExplicit || u.hasLooseBVars || v.hasLooseBVars then break
    let some argRel ← try some <$> synthTypeRel a b catch _ => pure none | break
    rel ← mkAppM ``Rel.arr #[argRel, rel]
    left := left.appFn!
    right := right.appFn!
  let reqTy ← mkForallFVars (← getLCtx).getFVars (mkApp2 rel left right) (usedOnly := true)
  check reqTy
  -- A stable, qualified signature can be grouped across namespaces and pasted
  -- into a bridge module. No placeholder proof is introduced.
  let reqStr ← withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.fieldNotation false) do
    pure ((← ppExpr reqTy).pretty 1000000)
  let absName := fAbs.constName?.map (·.getString!) |>.getD "abs"
  let concName := fConc.constName?.map (·.getString!) |>.getD "conc"
  let label := Name.mkSimple s!"{absName}_{concName}_rel"
  return {
    absOp := fAbs
    concOp := fConc
    requiredType := reqTy
    suggestedDecl := s!"@[parametric] theorem {label} : {reqStr}"
  }

/-- Check if an expression is a `LE.le` or `GE.ge` comparison, normalizing `a ≥ b` to `b ≤ a`. -/
private def matchLe? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``LE.le 4 then
    let args := e.getAppArgs
    return some (args[0]!, args[1]!, args[2]!, args[3]!)
  if e.isAppOfArity ``GE.ge 4 then
    let args := e.getAppArgs
    return some (args[0]!, args[1]!, args[3]!, args[2]!)
  return none

/-- Check if an expression is a `LT.lt` or `GT.gt` comparison, normalizing `a > b` to `b < a`. -/
private def matchLt? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``LT.lt 4 then
    let args := e.getAppArgs
    return some (args[0]!, args[1]!, args[2]!, args[3]!)
  if e.isAppOfArity ``GT.gt 4 then
    let args := e.getAppArgs
    return some (args[0]!, args[1]!, args[3]!, args[2]!)
  return none

mutual

/-- Synthesize a proof term of `PropRel pol P Q` directly by structural recursion on `P` and `Q`
in parametricity context `ctx` (no tactic search!). -/
partial def synthProp (pol : Polarity) (P Q : Expr) (ctx : Array RelBind) : SynthM Expr := do
  let P ← instantiateMVars P
  let Q ← instantiateMVars Q
  -- 0. Definitional equality shortcut
  if ← isDefEq P Q then
    return mkPropRelRefl pol P

  -- 1. `True` / `False`
  if P.isConstOf ``True && Q.isConstOf ``True then
    match pol with
    | .pos => return ← mkAppM ``propIff_to_imp #[mkConst ``rel_true_bi]
    | .neg => return ← mkAppM ``propIff_to_revImp #[mkConst ``rel_true_bi]
    | .bi  => return mkConst ``rel_true_bi
  if P.isConstOf ``False && Q.isConstOf ``False then
    match pol with
    | .pos => return ← mkAppM ``propIff_to_imp #[mkConst ``rel_false_bi]
    | .neg => return ← mkAppM ``propIff_to_revImp #[mkConst ``rel_false_bi]
    | .bi  => return mkConst ``rel_false_bi

  -- 2. `Not` (`¬ P₁` vs `¬ Q₁`) — flips polarity!
  if P.isAppOfArity ``Not 1 && Q.isAppOfArity ``Not 1 then
    let h ← synthProp pol.flip P.appArg! Q.appArg! ctx
    match pol with
    | .pos => return ← mkAppM ``rel_not_pos #[h]
    | .neg => return ← mkAppM ``rel_not_neg #[h]
    | .bi  => return ← mkAppM ``rel_not_bi #[h]

  -- 3. `And` (`P₁ ∧ P₂` vs `Q₁ ∧ Q₂`)
  if P.isAppOfArity ``And 2 && Q.isAppOfArity ``And 2 then
    let pa := P.getAppArgs; let qa := Q.getAppArgs
    let h₁ ← synthProp pol pa[0]! qa[0]! ctx
    let h₂ ← synthProp pol pa[1]! qa[1]! ctx
    match pol with
    | .pos => return ← mkAppM ``rel_and_pos #[h₁, h₂]
    | .neg => return ← mkAppM ``rel_and_neg #[h₁, h₂]
    | .bi  => return ← mkAppM ``rel_and_bi #[h₁, h₂]

  -- 4. `Or` (`P₁ ∨ P₂` vs `Q₁ ∨ Q₂`)
  if P.isAppOfArity ``Or 2 && Q.isAppOfArity ``Or 2 then
    let pa := P.getAppArgs; let qa := Q.getAppArgs
    let h₁ ← synthProp pol pa[0]! qa[0]! ctx
    let h₂ ← synthProp pol pa[1]! qa[1]! ctx
    match pol with
    | .pos => return ← mkAppM ``rel_or_pos #[h₁, h₂]
    | .neg => return ← mkAppM ``rel_or_neg #[h₁, h₂]
    | .bi  => return ← mkAppM ``rel_or_bi #[h₁, h₂]

  -- 5. `Iff` (`P₁ ↔ P₂` vs `Q₁ ↔ Q₂`)
  if P.isAppOfArity ``Iff 2 && Q.isAppOfArity ``Iff 2 then
    let pa := P.getAppArgs; let qa := Q.getAppArgs
    let h₁ ← synthProp .bi pa[0]! qa[0]! ctx
    let h₂ ← synthProp .bi pa[1]! qa[1]! ctx
    match pol with
    | .pos => return ← mkAppM ``rel_iff_pos #[h₁, h₂]
    | .neg => return ← mkAppM ``rel_iff_neg #[h₁, h₂]
    | .bi  => return ← mkAppM ``rel_iff_bi #[h₁, h₂]

  -- 6. `Exists` (`∃ a : A, P' a` vs `∃ b : B, Q' b` or `∃ b : B, Valid b ∧ Q'' b`)
  if P.isAppOfArity ``Exists 2 && Q.isAppOfArity ``Exists 2 then
    let pa := P.getAppArgs; let qa := Q.getAppArgs
    let A := pa[0]!; let B := qa[0]!
    let pLam := pa[1]!; let qLam := qa[1]!
    let R ← synthTypeRel A B
    -- Check for domain-guarded concrete existential `∃ b, Valid b ∧ Q'' b`
    let guardedResult? ← do
      match qLam with
      | .lam bn bd qBody bbi =>
        if qBody.isAppOfArity ``And 2 then
          let qAndArgs := qBody.getAppArgs
          let validPred := Expr.lam bn bd qAndArgs[0]! bbi
          let qInner := Expr.lam bn bd qAndArgs[1]! bbi
          let canGuarded ← match pol with
            | .pos =>
              let lt? ← synthInstance? (← mkAppM ``LeftTotal #[R])
              let riv? ← synthInstance? (← mkAppM ``RelImpliesValid #[R, validPred])
              pure (lt?.isSome && riv?.isSome)
            | .neg =>
              let drt? ← synthInstance? (← mkAppM ``DomainRightTotal #[R, validPred])
              pure drt?.isSome
            | .bi =>
              let lt? ← synthInstance? (← mkAppM ``LeftTotal #[R])
              let drt? ← synthInstance? (← mkAppM ``DomainRightTotal #[R, validPred])
              let riv? ← synthInstance? (← mkAppM ``RelImpliesValid #[R, validPred])
              pure (lt?.isSome && drt?.isSome && riv?.isSome)
          if canGuarded then
            let savedMeta : Meta.SavedState ← Meta.saveState
            let savedMissing ← get
            try
              let hBody ← withLocalDeclD `a A fun a =>
                withLocalDeclD `b B fun b =>
                  withLocalDeclD `hab (mkApp2 R a b) fun hab => do
                    let pA := (mkApp pLam a).headBeta
                    let qB := (mkApp qInner b).headBeta
                    let prf ← synthProp pol pA qB (ctx.push { a, b, rel := R, hab })
                    mkLambdaFVars #[a, b, hab] prf
              let res ← match pol with
                | .pos =>
                  mkAppOptM ``transfer_exists_with_valid #[A, B, R, validPred, none, none, pLam, qInner, hBody]
                | .neg =>
                  mkAppOptM ``transfer_exists_domain_rev #[A, B, R, validPred, none, pLam, qInner, hBody]
                | .bi  =>
                  mkAppOptM ``transfer_exists_domain_iff #[A, B, R, validPred, none, none, none, pLam, qInner, hBody]
              pure (some res)
            catch _ =>
              savedMeta.restore
              set savedMissing
              pure none
          else pure none
        else pure none
      | _ => pure none
    if let some res := guardedResult? then
      return res
    -- Standard existential transfer
    let hBody ← withLocalDeclD `a A fun a =>
      withLocalDeclD `b B fun b =>
        withLocalDeclD `hab (mkApp2 R a b) fun hab => do
          let pA := (mkApp pLam a).headBeta
          let qB := (mkApp qLam b).headBeta
          let prf ← synthProp pol pA qB (ctx.push { a, b, rel := R, hab })
          mkLambdaFVars #[a, b, hab] prf
    match pol with
    | .pos => return ← mkAppM ``transfer_exists #[hBody]
    | .neg => return ← mkAppM ``transfer_exists_rev #[hBody]
    | .bi  => return ← mkAppM ``transfer_exists_iff #[hBody]

  -- 7. Universal quantifiers and implications (`∀` / `→`)
  match P, Q with
  | .forallE pn A pBody pbi, .forallE qn B qBody qbi =>
    -- 7a. Non-dependent propositional implication (`P₁ → P₂` vs `Q₁ → Q₂`)
    if !pBody.hasLooseBVars && !qBody.hasLooseBVars && (← isProp A) && (← isProp B) then
      let h₁ ← synthProp pol.flip A B ctx
      let h₂ ← synthProp pol pBody qBody ctx
      match pol with
      | .pos => return ← mkAppM ``rel_imp_pos #[h₁, h₂]
      | .neg => return ← mkAppM ``rel_imp_neg #[h₁, h₂]
      | .bi  => return ← mkAppM ``rel_imp_bi #[h₁, h₂]
    -- 7b. Quantifier over data types `A` and `B`
    let R ← synthTypeRel A B
    -- Check for concrete domain validity guard: `∀ b : B, Valid b → Q'' b`
    let domainGuarded? ← do
      let probe? ← withLocalDecl qn qbi B fun b => do
        let qBodyB := qBody.instantiate1 b
        match qBodyB with
        | .forallE _ vB qInnerB _ =>
          if !qInnerB.hasLooseBVars && (← isProp vB) then
            let validPred ← mkLambdaFVars #[b] vB
            let qPred ← mkLambdaFVars #[b] qInnerB
            pure (some (validPred, qPred))
          else pure none
        | _ => pure none
      match probe? with
      | none => pure none
      | some (validPred, qPred) =>
        let drt? ← synthInstance? (← mkAppM ``DomainRightTotal #[R, validPred])
        let canUse ← match pol with
          | .pos => pure drt?.isSome
          | .neg =>
            let lt? ← synthInstance? (← mkAppM ``LeftTotal #[R])
            let riv? ← synthInstance? (← mkAppM ``RelImpliesValid #[R, validPred])
            pure (lt?.isSome && riv?.isSome)
          | .bi =>
            let lt? ← synthInstance? (← mkAppM ``LeftTotal #[R])
            let riv? ← synthInstance? (← mkAppM ``RelImpliesValid #[R, validPred])
            pure (drt?.isSome && lt?.isSome && riv?.isSome)
        if canUse then
          -- Only allow falling back to unguarded `transfer_forall` if the unguarded grade exists;
          -- otherwise propagate exact inner diagnostics / missing leaf bridges!
          let hasUnguarded ← match pol with
            | .pos => Option.isSome <$> synthInstance? (← mkAppM ``RightTotal #[R])
            | .neg => Option.isSome <$> synthInstance? (← mkAppM ``LeftTotal #[R])
            | .bi  => do
              let a ← synthInstance? (← mkAppM ``LeftTotal #[R])
              let b ← synthInstance? (← mkAppM ``RightTotal #[R])
              pure (a.isSome && b.isSome)
          let runGuarded : SynthM Expr := do
            let hBody ← withLocalDecl pn pbi A fun a =>
              withLocalDecl qn qbi B fun b =>
                withLocalDeclD `hab (mkApp2 R a b) fun hab => do
                  let pA := pBody.instantiate1 a
                  let qB := (mkApp qPred b).headBeta
                  let prf ← synthProp pol pA qB (ctx.push { a, b, rel := R, hab })
                  mkLambdaFVars #[a, b, hab] prf
            let pPred := Expr.lam pn A pBody pbi
            match pol with
            | .pos =>
              let inst := drt?.get!
              mkAppOptM ``transfer_forall_domain #[A, B, R, validPred, inst, pPred, qPred, hBody]
            | .neg =>
              mkAppOptM ``transfer_forall_domain_rev #[A, B, R, validPred, none, none, pPred, qPred, hBody]
            | .bi =>
              mkAppOptM ``transfer_forall_domain_iff #[A, B, R, validPred, none, drt?, none, pPred, qPred, hBody]
          if !hasUnguarded then
            pure (some (← runGuarded))
          else
            let savedMeta : Meta.SavedState ← Meta.saveState
            let savedMissing ← get
            try
              pure (some (← runGuarded))
            catch _ =>
              savedMeta.restore
              set savedMissing
              pure none
        else pure none
    if let some res := domainGuarded? then
      return res
    -- 7c. Standard universal quantifier transfer (`transfer_forall[_rev|_iff]`)
    let hBody ← withLocalDecl pn pbi A fun a =>
      withLocalDecl qn qbi B fun b =>
        withLocalDeclD `hab (mkApp2 R a b) fun hab => do
          let pA := pBody.instantiate1 a
          let qB := qBody.instantiate1 b
          let prf ← synthProp pol pA qB (ctx.push { a, b, rel := R, hab })
          mkLambdaFVars #[a, b, hab] prf
    let pPred := Expr.lam pn A pBody pbi
    let qPred := Expr.lam qn B qBody qbi
    match pol with
    | .pos => return ← mkAppOptM ``transfer_forall #[A, B, R, none, pPred, qPred, hBody]
    | .neg => return ← mkAppOptM ``transfer_forall_rev #[A, B, R, none, pPred, qPred, hBody]
    | .bi  => return ← mkAppOptM ``transfer_forall_iff #[A, B, R, none, none, pPred, qPred, hBody]
  | _, _ => pure ()

  -- 8. Equality (`a₁ = a₂` vs `b₁ = b₂`)
  if P.isAppOfArity ``Eq 3 && Q.isAppOfArity ``Eq 3 then
    let pa := P.getAppArgs; let qa := Q.getAppArgs
    let R ← synthTypeRel pa[0]! qa[0]!
    let h₁ ← synthTermRel R pa[1]! qa[1]! ctx
    let h₂ ← synthTermRel R pa[2]! qa[2]! ctx
    let eqArgs := #[pa[1]!, qa[1]!, h₁, pa[2]!, qa[2]!, h₂]
    if ← isEqRel R then
      let hIff ← mkAppM ``rel_eq_self eqArgs
      match pol with
      | .pos => return ← mkAppM ``propIff_to_imp #[hIff]
      | .neg => return ← mkAppM ``propIff_to_revImp #[hIff]
      | .bi  => return hIff
    match pol with
    | .pos => return ← mkAppM ``rel_eq_pos eqArgs
    | .neg => return ← mkAppM ``rel_eq_neg eqArgs
    | .bi  => return ← mkAppM ``rel_eq_bi eqArgs

  -- 9. Disequality (`a₁ ≠ a₂` vs `b₁ ≠ b₂`)
  if P.isAppOfArity ``Ne 3 && Q.isAppOfArity ``Ne 3 then
    let pa := P.getAppArgs; let qa := Q.getAppArgs
    let R ← synthTypeRel pa[0]! qa[0]!
    let h₁ ← synthTermRel R pa[1]! qa[1]! ctx
    let h₂ ← synthTermRel R pa[2]! qa[2]! ctx
    let neArgs := #[pa[1]!, qa[1]!, h₁, pa[2]!, qa[2]!, h₂]
    if ← isEqRel R then
      let hIff ← mkAppM ``rel_ne_self neArgs
      match pol with
      | .pos => return ← mkAppM ``propIff_to_imp #[hIff]
      | .neg => return ← mkAppM ``propIff_to_revImp #[hIff]
      | .bi  => return hIff
    match pol with
    | .pos => return ← mkAppM ``rel_ne_pos neArgs
    | .neg => return ← mkAppM ``rel_ne_neg neArgs
    | .bi  => return ← mkAppM ``rel_ne_bi neArgs

  -- 10. Order comparisons (`≤` / `≥` and `<` / `>`)
  if let (some (tA, _, a₁, a₂), some (tB, _, b₁, b₂)) := (← matchLe? P, ← matchLe? Q) then
    let R ← synthTypeRel tA tB
    let h₁ ← synthTermRel R a₁ b₁ ctx
    let h₂ ← synthTermRel R a₂ b₂ ctx
    let leArgs := #[a₁, b₁, h₁, a₂, b₂, h₂]
    match pol with
    | .pos => return ← mkAppM ``rel_le_pos leArgs
    | .neg => return ← mkAppM ``rel_le_neg leArgs
    | .bi  => return ← mkAppM ``rel_le_bi leArgs

  if let (some (tA, _, a₁, a₂), some (tB, _, b₁, b₂)) := (← matchLt? P, ← matchLt? Q) then
    let R ← synthTypeRel tA tB
    let h₁ ← synthTermRel R a₁ b₁ ctx
    let h₂ ← synthTermRel R a₂ b₂ ctx
    let ltArgs := #[a₁, b₁, h₁, a₂, b₂, h₂]
    match pol with
    | .pos => return ← mkAppM ``rel_lt_pos ltArgs
    | .neg => return ← mkAppM ``rel_lt_neg ltArgs
    | .bi  => return ← mkAppM ``rel_lt_bi ltArgs

  -- 11. General atomic predicate: delegate to `synthTermRel (PropRel pol) P Q ctx`
  synthTermRel (mkPropRelConst pol) P Q ctx

/-- Synthesize a proof term of `R t_abs t_conc` in parametricity context `ctx`.
Records an exact minimal missing bridge when a leaf pair `(f_abs, f_conc)` has no `@[parametric]`
proof in scope. -/
partial def synthTermRel (R : Expr) (t_abs t_conc : Expr) (ctx : Array RelBind) : SynthM Expr := do
  let R ← instantiateMVars R
  let t_abs ← instantiateMVars t_abs
  let t_conc ← instantiateMVars t_conc

  -- Rule 1: Context variable lookup (`Ξ`)
  for b in ctx do
    if (← isDefEq b.a t_abs) && (← isDefEq b.b t_conc) && (← isDefEq b.rel R) then
      return b.hab

  -- Rule 2: Definitional equality when `R` is `Eq` (or `PropRel` with identical props)
  if ← isEqRel R then
    if ← isDefEq t_abs t_conc then
      return ← mkEqRefl t_abs
  if R.isConstOf ``PropImp || R.isConstOf ``PropRevImp || R.isConstOf ``PropIff then
    if ← isDefEq t_abs t_conc then
      if R.isConstOf ``PropIff then return mkApp (mkConst ``propIff_refl) t_abs
      else return mkApp (mkConst ``propImp_refl) t_abs

  -- Rule 3: Higher-order `Rel.arr R₁ R₂` → eta-expand & bind `(a, b, hab : R₁ a b)`
  if R.isAppOf ``Rel.arr then
    let rArgs := R.getAppArgs
    if rArgs.size == 6 then
      let A₁ := rArgs[0]!; let B₁ := rArgs[1]!
      let R₁ := rArgs[4]!; let R₂ := rArgs[5]!
      return ← withLocalDeclD `a A₁ fun a =>
        withLocalDeclD `b B₁ fun b =>
          withLocalDeclD `hab (mkApp2 R₁ a b) fun hab => do
            let bodyA := (mkApp t_abs a).headBeta
            let bodyB := (mkApp t_conc b).headBeta
            let prf ← synthTermRel R₂ bodyA bodyB (ctx.push { a, b, rel := R₁, hab })
            mkLambdaFVars #[a, b, hab] prf

  -- Rule 4: Filter registered bridges by head constant pair
  let hAbs? := t_abs.getAppFn.constName?
  let hConc? := t_conc.getAppFn.constName?
  let entries ← lookupParametricEntries hAbs? hConc?
  let targetProp := mkApp2 R t_abs t_conc
  -- Also allow weakening a `PropIff` lemma when `R` is `PropImp` or `PropRevImp`
  let targets : Array (Expr × (Expr → MetaM Expr)) :=
    if R.isConstOf ``PropImp then
      #[(targetProp, pure), (mkApp2 (mkConst ``PropIff) t_abs t_conc, fun e => mkAppM ``propIff_to_imp #[e])]
    else if R.isConstOf ``PropRevImp then
      #[(targetProp, pure), (mkApp2 (mkConst ``PropIff) t_abs t_conc, fun e => mkAppM ``propIff_to_revImp #[e])]
    else
      #[(targetProp, pure)]

  let mut nested : Array MissingBridge := #[]
  for entry in entries do
    for (goalTy, wrap) in targets do
      let savedMeta : Meta.SavedState ← Meta.saveState
      let savedMissing ← get
      let attempt? ← try
        let c ← mkConstWithFreshMVarLevels entry.declName
        let cTy ← inferType c
        let (appExpr, concl, mvars, bis) ← peelParametricLemma c cTy
        if ← isDefEq concl goalTy then
          -- First pass: solve typeclass instances
          let mut ok := true
          for i in [:mvars.size] do
            let mv := mvars[i]!
            if !(← mv.mvarId!.isAssigned) && bis[i]!.isInstImplicit then
              let mvTy ← instantiateMVars (← inferType mv)
              match ← synthInstance? mvTy with
              | some inst =>
                if !(← isDefEq mv inst) then ok := false; break
              | none => ok := false; break
          if !ok then pure none
          else
            -- Second pass: fill ground-first relational subgoals, then higher-order `Rel.arr` subgoals
            let mut deferred : Array Expr := #[]
            for mv in mvars do
              if ← mv.mvarId!.isAssigned then continue
              let mvTy ← instantiateMVars (← inferType mv)
              if ← isProp mvTy then
                if mvTy.isAppOf ``Rel.arr then
                  deferred := deferred.push mv
                else
                  let mvArgs := mvTy.getAppArgs
                  if mvArgs.size ≥ 2 then
                    let bSub := mvArgs[mvArgs.size - 1]!
                    let aSub := mvArgs[mvArgs.size - 2]!
                    let rSub := mkAppN mvTy.getAppFn (mvArgs.extract 0 (mvArgs.size - 2))
                    let subPrf ← synthTermRel rSub aSub bSub ctx
                    if !(← isDefEq mv subPrf) then ok := false; break
                  else
                    ok := false; break
            if ok then
              -- Fill any remaining relation-type mvars via `synthTypeRel` before higher-order subgoals
              for mv in mvars do
                if ← mv.mvarId!.isAssigned then continue
                let mvTy ← instantiateMVars (← inferType mv)
                if let some (rA, rB) ← do
                  match ← whnf mvTy with
                  | .forallE _ dA body _ =>
                    match ← whnf body with
                    | .forallE _ dB (.sort .zero) _ =>
                      if !dB.hasLooseBVars && !dA.hasExprMVar && !dB.hasExprMVar then pure (some (dA, dB))
                      else pure none
                    | _ => pure none
                  | _ => pure none
                then
                  let rSynth ← synthTypeRel rA rB
                  let _ ← isDefEq mv rSynth
              -- Solve deferred `Rel.arr` subgoals
              for mv in deferred do
                if ← mv.mvarId!.isAssigned then continue
                let mvTy ← instantiateMVars (← inferType mv)
                let mvArgs := mvTy.getAppArgs
                if mvArgs.size ≥ 2 then
                  let bSub := mvArgs[mvArgs.size - 1]!
                  let aSub := mvArgs[mvArgs.size - 2]!
                  let rSub := mkAppN mvTy.getAppFn (mvArgs.extract 0 (mvArgs.size - 2))
                  let subPrf ← synthTermRel rSub aSub bSub ctx
                  if !(← isDefEq mv subPrf) then ok := false; break
                else
                  ok := false; break
            if ok then
              let mut allAssigned := true
              for mv in mvars do
                if !(← mv.mvarId!.isAssigned) then
                  allAssigned := false; break
              if allAssigned then
                let res ← instantiateMVars (← wrap appExpr)
                pure (some res)
              else pure none
            else pure none
        else pure none
      catch _ =>
        pure none
      match attempt? with
      | some res => return res
      | none =>
        if nested.isEmpty then nested := (← get).extract savedMissing.size
        savedMeta.restore
        set savedMissing

  -- Rule 5: Congruence for identical head function under `Eq` (handles `+`, `-`, `*`, `min`, etc. automatically!)
  if ← isEqRel R then
    let fAbs := t_abs.getAppFn
    let fConc := t_conc.getAppFn
    let aArgs := t_abs.getAppArgs
    let bArgs := t_conc.getAppArgs
    if aArgs.size == bArgs.size && aArgs.size > 0 && (← isDefEq fAbs fConc) then
      let savedMissing ← get
      let cong? ← try
        let mut prf ← mkEqRefl fAbs
        let mut ok := true
        for i in [:aArgs.size] do
          let ai := aArgs[i]!
          let bi := bArgs[i]!
          if ← isDefEq ai bi then
            -- Use `congrFun` if dependent or `congrArg` via `mkCongr`
            prf ← mkCongrFun prf ai
          else
            let tAi ← inferType ai
            let tBi ← inferType bi
            if ← isDefEq tAi tBi then
              let hi ← synthTermRel (← mkAppOptM ``Eq #[tAi]) ai bi ctx
              prf ← mkCongr prf hi
            else
              ok := false; break
        if ok then pure (some prf) else pure none
      catch _ => pure none
      if let some prf := cong? then return prf
      if nested.isEmpty then nested := (← get).extract savedMissing.size
      set savedMissing

  -- Keep the missing leaf inside a registered bridge or congruence, instead of
  -- asking for another copy of the already available outer operation.
  if !nested.isEmpty then
    for mb in nested do recordMissing mb
    throwError "missing parametricity bridge: {nested[0]!.suggestedDecl}"

  -- Rule 6: Missing leaf bridge — emit exact minimal required relational bridge!
  let mb ← buildMissingBridge R t_abs t_conc
  recordMissing mb
  throwError "missing parametricity bridge for `{mb.absOp}` and `{mb.concOp}`: need `{mb.requiredType}`"

end

/-- Top-level `MetaM` entry point: given base representation relations `rels`, an abstract
theorem term `thmAbs : T_abs`, and a target concrete proposition `targetType : Prop`,
constructs a kernel-checkable proof term of `targetType` directly by composing
`transfer_forall[_domain]`, `transfer_exists[_with_valid]`, `Rel.arr`, and `@[parametric]`
bridges without tactic search.

When a leaf operation lacks a `@[parametric]` bridge, returns `.missingBridges` containing
the exact required `Rel.arr ... op_abs op_conc` bridge type(s). -/
def synthesizeRelTransfer (rels : Array Expr) (thmAbs : Expr) (targetType : Expr)
    (extraEntries : Array ParametricEntry := #[]) : MetaM SynthResult := do
  -- Also include globally registered `@[parametric_rel]` relations
  let env ← getEnv
  let mut allRels := rels
  for rName in parametricRelExt.getState env do
    let rExpr ← mkConstWithFreshMVarLevels rName
    allRels := allRels.push rExpr
  let absType ← instantiateMVars (← inferType thmAbs)
  let targetType ← instantiateMVars targetType
  let ctx : SynthCtx := { rels := allRels, extraEntries }
  let (res, missing) ← (do
    try
      let impProof ← synthProp .pos absType targetType #[]
      let impProof ← instantiateMVars impProof
      let fullProof := mkApp impProof thmAbs
      let fullProof ← instantiateMVars fullProof
      check fullProof
      return Except.ok (fullProof, impProof)
    catch e =>
      return Except.error (← e.toMessageData.toString)
  ).run ctx |>.run #[]
  match res with
  | .ok (proof, impProof) => return .ok proof impProof
  | .error msg =>
    if !missing.isEmpty then
      return .missingBridges missing msg
    else
      return .error msg

/-! ### User-Facing Command `#transport_parametric` and Tactic `transport_parametric` -/

/-- Resolve relation expressions from optional `[R₁, R₂, ...]` syntax. -/
private def elabRelList (relsStx : Option (Syntax.TSepArray `term ",")) : TermElabM (Array Expr) := do
  match relsStx with
  | none => return #[]
  | some arr =>
    let mut out : Array Expr := #[]
    for stx in arr.getElems do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      out := out.push (← instantiateMVars e)
    return out

/-- The worker uses the diagnostic tag, independent of diagnostic layout and truncation. -/
def bridgeSignatures (msg : MessageData) : Array String :=
  match msg.kind with
  | .str `transport.missingBridges data =>
    (Json.parse data >>= fromJson?).toOption.getD #[]
  | _ => #[]

private def formatMissingBridges (bridges : Array MissingBridge) (detail : String) : MessageData :=
  let signatures := bridges.map (·.suggestedDecl)
  let tag := Name.str `transport.missingBridges (toJson signatures).compress
  .tagged tag <| MessageData.ofFormat <| Format.text <|
    s!"transport_parametric: missing parametricity bridge(s) ({detail}):\n  " ++
      String.intercalate "\n  " signatures.toList

/-- Tactic syntax: `transport_parametric [R₁, R₂] using thm_abs` (or `transport_parametric using thm_abs`).
Directly assigns the current goal with a kernel-checked parametricity proof term (no tactic search!). -/
syntax (name := transportParametricTac)
  "transport_parametric" ("[" term,* "]")? " using " term : tactic

@[tactic transportParametricTac]
def evalTransportParametricTac : Tactic := fun stx => do
  match stx with
  | `(tactic| transport_parametric $[ [ $relsStx,* ] ]? using $thmStx) =>
    withMainContext do
      let goalMVar ← getMainGoal
      let targetType ← goalMVar.getType
      let rels ← elabRelList relsStx
      let thmExpr ← Term.elabTerm thmStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let thmExpr ← instantiateMVars thmExpr
      match ← synthesizeRelTransfer rels thmExpr targetType with
      | .ok proof _ =>
        goalMVar.assign proof
        replaceMainGoal []
      | .missingBridges bridges detail =>
        throwError (formatMissingBridges bridges detail)
      | .error msg =>
        throwError "transport_parametric failed: {msg}"
  | _ => throwUnsupportedSyntax

/-- Command syntax:
- `#transport_parametric [R₁, R₂] thm_abs : TargetType` — synthesizes, kernel-checks, and reports
  the parametricity transfer proof (or reports exact minimal missing bridge lemmas).
- `#transport_parametric [R₁, R₂] thm_abs as newName : TargetType` — synthesizes and adds
  `theorem newName : TargetType` directly to the environment (kernel-checked!). -/
syntax (name := transportParametricCmd)
  "#transport_parametric" ("[" term,* "]")? term (" as " ident)? " : " term : command

@[command_elab transportParametricCmd]
def elabTransportParametricCmd : CommandElab := fun stx => do
  match stx with
  | `(#transport_parametric $[ [ $relsStx,* ] ]? $thmStx $[ as $nameStx ]? : $targetStx) =>
    liftTermElabM do
      let rels ← elabRelList relsStx
      let thmExpr ← Term.elabTerm thmStx none
      let targetType ← Term.elabTerm targetStx (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      let thmExpr ← instantiateMVars thmExpr
      let targetType ← instantiateMVars targetType
      match ← synthesizeRelTransfer rels thmExpr targetType with
      | .ok proof _ =>
        match nameStx with
        | some idStx =>
          let ns ← getCurrNamespace
          let declName := ns ++ idStx.getId
          let levelParams := (collectLevelParams {} targetType).params
          let levelParams := (collectLevelParams { params := levelParams } proof).params
          addDecl (.thmDecl {
            name := declName
            levelParams := levelParams.toList
            type := targetType
            value := proof
          })
          logInfo m!"#transport_parametric: declared `{declName}`"
        | none =>
          logInfo m!"#transport_parametric succeeded:\n  proof : {targetType}\n  term  := {proof}"
      | .missingBridges bridges detail =>
        throwError (formatMissingBridges bridges detail)
      | .error msg =>
        throwError "#transport_parametric failed: {msg}"
  | _ => throwUnsupportedSyntax

end MetaSynthesizer

end Transport.Parametricity
