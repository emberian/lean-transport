module
public import Transport.Parametricity

/-!
# Polynomial datatype repair

Adapted from the polynomial repair development in Qsag.Tactic.CathedralKit,
following Plante et al., Proof Repair and (Co)algebra Equivalences, §§3–4.
Keep the two initial algebras separate in executable code. The configuration
is needed only in the correctness proof.
-/

@[expose] public section

namespace Transport

set_option autoImplicit false

universe u v w w₁ w₂

/-- Polynomial endofunctor `P_{A, B}(X) := (a : A) × (B a → X)`. -/
abbrev PolyF (A : Type u) (B : A → Type v) (X : Type w) : Type (max u v w) :=
  (a : A) × (B a → X)

namespace PolyF

def map {A : Type u} {B : A → Type v} {X : Type w₁} {Y : Type w₂}
    (f : X → Y) : PolyF A B X → PolyF A B Y
  | ⟨a, k⟩ => ⟨a, fun b => f (k b)⟩

@[simp] theorem map_id {A : Type u} {B : A → Type v} {X : Type w} (t : PolyF A B X) :
    PolyF.map (fun x => x) t = t := by
  cases t; rfl

theorem map_comp {A : Type u} {B : A → Type v} {X : Type w} {Y : Type w₁} {Z : Type w₂}
    (g : Y → Z) (f : X → Y) (t : PolyF A B X) :
    PolyF.map g (PolyF.map f t) = PolyF.map (fun x => g (f x)) t := by
  cases t; rfl

end PolyF

/-- Polynomial `P`-algebra `PolyF A B X → X`. -/
structure PAlg (A : Type u) (B : A → Type v) (X : Type w) where
  op : PolyF A B X → X

/-- Homomorphism of `P`-algebras `(X, α) → (Y, β)`. -/
structure PAlgHom {A : Type u} {B : A → Type v} {X : Type w₁} {Y : Type w₂}
    (α : PAlg A B X) (β : PAlg A B Y) where
  toFun : X → Y
  hom_comm : ∀ t : PolyF A B X, toFun (α.op t) = β.op (PolyF.map toFun t)

/-- Homotopy-initial `P`-algebra (`fold`, `fold_beta`, `fold_eta`). -/
structure InitPAlg (A : Type u) (B : A → Type v) (C : Type w) where
  alg : PAlg A B C
  fold : ∀ {Y : Type w}, PAlg A B Y → C → Y
  fold_beta : ∀ {Y : Type w} (γ : PAlg A B Y) (t : PolyF A B C),
    fold γ (alg.op t) = γ.op (PolyF.map (fold γ) t)
  fold_eta : ∀ {Y : Type w} (γ : PAlg A B Y) (h : C → Y),
    (∀ t : PolyF A B C, h (alg.op t) = γ.op (PolyF.map h t)) →
    ∀ x : C, h x = fold γ x

namespace InitPAlg

theorem fold_self {A : Type u} {B : A → Type v} {C : Type w}
    (I : InitPAlg A B C) (x : C) : I.fold I.alg x = x :=
  (I.fold_eta I.alg (fun c => c) (fun t => by simp [PolyF.map_id]) x).symm

def totalAlg {A : Type u} {B : A → Type v} {C : Type w}
    (I : InitPAlg A B C) (P : C → Type w)
    (cases : (a : A) → (k : B a → C) → ((b : B a) → P (k b)) → P (I.alg.op ⟨a, k⟩)) :
    PAlg A B ((x : C) × P x) where
  op := fun ⟨a, tk⟩ =>
    ⟨I.alg.op ⟨a, fun b => (tk b).1⟩, cases a (fun b => (tk b).1) (fun b => (tk b).2)⟩

def totalFold {A : Type u} {B : A → Type v} {C : Type w}
    (I : InitPAlg A B C) (P : C → Type w)
    (cases : (a : A) → (k : B a → C) → ((b : B a) → P (k b)) → P (I.alg.op ⟨a, k⟩)) :
    C → (x : C) × P x :=
  I.fold (I.totalAlg P cases)

theorem totalFold_fst {A : Type u} {B : A → Type v} {C : Type w}
    (I : InitPAlg A B C) (P : C → Type w)
    (cases : (a : A) → (k : B a → C) → ((b : B a) → P (k b)) → P (I.alg.op ⟨a, k⟩))
    (x : C) : (I.totalFold P cases x).1 = x := by
  have hfst : ∀ c : C, (I.totalFold P cases c).1 = I.fold I.alg c := by
    apply I.fold_eta I.alg (fun c => (I.totalFold P cases c).1)
    intro ⟨a, k⟩
    exact congrArg Sigma.fst (I.fold_beta (I.totalAlg P cases) ⟨a, k⟩)
  rw [hfst x, I.fold_self x]

/-- Total-space dependent eliminator derived from `InitPAlg` without univalence. -/
def elim {A : Type u} {B : A → Type v} {C : Type w}
    (I : InitPAlg A B C) (P : C → Type w)
    (cases : (a : A) → (k : B a → C) → ((b : B a) → P (k b)) → P (I.alg.op ⟨a, k⟩))
    (x : C) : P x :=
  I.totalFold_fst P cases x ▸ (I.totalFold P cases x).2

theorem elimProp {A : Type u} {B : A → Type v} {C : Type w}
    (I : InitPAlg A B C) (P : C → Prop)
    (cases : (a : A) → (k : B a → C) → ((b : B a) → P (k b)) → P (I.alg.op ⟨a, k⟩))
    (x : C) : P x := by
  let subAlg : PAlg A B { c : C // P c } :=
    { op := fun ⟨a, tk⟩ => ⟨I.alg.op ⟨a, fun b => (tk b).1⟩,
        cases a (fun b => (tk b).1) (fun b => (tk b).2)⟩ }
  let sect := I.fold subAlg
  have hfst : ∀ c : C, (sect c).1 = c := fun c =>
    (I.fold_eta I.alg (fun z => (sect z).1)
      (fun ⟨a, k⟩ => congrArg Subtype.val (I.fold_beta subAlg ⟨a, k⟩)) c).trans (I.fold_self c)
  exact hfst x ▸ (sect x).2

end InitPAlg

/-- Algebra configuration between carriers `C` and `D` (`arXiv:2610.36669v1` Definition 3.13). -/
abbrev AlgConfig (A : Type u) (B : A → Type v) (C D : Type w) :=
  InitPAlg A B C × InitPAlg A B D

namespace AlgConfig

abbrev forward {A : Type u} {B : A → Type v} {C D : Type w} (cfg : AlgConfig A B C D) : C → D :=
  cfg.1.fold cfg.2.alg

abbrev backward {A : Type u} {B : A → Type v} {C D : Type w} (cfg : AlgConfig A B C D) : D → C :=
  cfg.2.fold cfg.1.alg

theorem constr_ok {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : AlgConfig A B C D) (t : PolyF A B C) :
    cfg.forward (cfg.1.alg.op t) = cfg.2.alg.op (PolyF.map cfg.forward t) :=
  cfg.1.fold_beta cfg.2.alg t

/-- **Proposition 3.15 (`repair_by_instantiation`)**:
    Any `P`-algebra fold on `C` equals the *same* defining algebra `γ` folded on `D` after
    `cfg.forward`, justifying scar-free repair by re-instantiating `γ` directly on `D`. -/
theorem repair_by_instantiation {A : Type u} {B : A → Type v} {C D Y : Type w}
    (cfg : AlgConfig A B C D) (γ : PAlg A B Y) (x : C) :
    cfg.1.fold γ x = cfg.2.fold γ (cfg.forward x) := by
  symm
  apply cfg.1.fold_eta γ (fun c => cfg.2.fold γ (cfg.forward c))
  intro t
  rw [cfg.constr_ok, cfg.2.fold_beta γ, PolyF.map_comp]

theorem backward_forward {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : AlgConfig A B C D) (x : C) : cfg.backward (cfg.forward x) = x :=
  (cfg.repair_by_instantiation cfg.1.alg x).symm.trans (cfg.1.fold_self x)

theorem forward_backward {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : AlgConfig A B C D) (y : D) : cfg.forward (cfg.backward y) = y := by
  let symCfg : AlgConfig A B D C := (cfg.2, cfg.1)
  exact symCfg.backward_forward y

private theorem sigma_cast_symm {D : Type w} (P : D → Type w) {d₁ d₂ : D}
    (h : d₁ = d₂) (v : P d₂) :
    (⟨d₁, h.symm ▸ v⟩ : (y : D) × P y) = ⟨d₂, v⟩ := by
  cases h; rfl

private theorem elim_eq_of_sigma_eq {C D : Type w} (φ : C → D) (P : D → Type w)
    {x : C} {sc : (c : C) × P (φ c)} {sd : (d : D) × P d}
    (hPair : (⟨φ sc.1, sc.2⟩ : (d : D) × P d) = sd)
    (hc : sc.1 = x) (hd : sd.1 = φ x) :
    (hc ▸ sc.2 : P (φ x)) = (hd ▸ sd.2 : P (φ x)) := by
  rcases sc with ⟨c₀, pc⟩
  rcases sd with ⟨d₀, pd⟩
  dsimp only at hPair hc hd ⊢
  subst hc
  cases hPair
  cases hd
  rfl

abbrev pullbackCases {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : AlgConfig A B C D) (P : D → Type w)
    (casesD : (a : A) → (k : B a → D) → ((b : B a) → P (k b)) → P (cfg.2.alg.op ⟨a, k⟩)) :
    (a : A) → (k : B a → C) → ((b : B a) → P (cfg.forward (k b))) →
      P (cfg.forward (cfg.1.alg.op ⟨a, k⟩)) :=
  fun a k ih => (cfg.constr_ok ⟨a, k⟩).symm ▸ casesD a (fun b => cfg.forward (k b)) ih

/-- **Proposition 2.3(3) (`elim_repair_ok`)**:
    Dependent elimination over `C` equals native `D`-side dependent elimination at `cfg.forward x`. -/
theorem elim_repair_ok {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : AlgConfig A B C D) (P : D → Type w)
    (casesD : (a : A) → (k : B a → D) → ((b : B a) → P (k b)) → P (cfg.2.alg.op ⟨a, k⟩))
    (x : C) :
    cfg.1.elim (fun c => P (cfg.forward c)) (cfg.pullbackCases P casesD) x =
      cfg.2.elim P casesD (cfg.forward x) := by
  let casesC := cfg.pullbackCases P casesD
  let liftSigma : ((c : C) × P (cfg.forward c)) → ((d : D) × P d) :=
    fun ⟨c, pc⟩ => ⟨cfg.forward c, pc⟩
  have hPair :
      liftSigma (cfg.1.totalFold (fun c => P (cfg.forward c)) casesC x) =
        cfg.2.totalFold P casesD (cfg.forward x) := by
    have h₁ :
        liftSigma (cfg.1.totalFold (fun c => P (cfg.forward c)) casesC x) =
          cfg.1.fold (cfg.2.totalAlg P casesD) x := by
      apply cfg.1.fold_eta (cfg.2.totalAlg P casesD)
        (fun c => liftSigma (cfg.1.totalFold (fun z => P (cfg.forward z)) casesC c))
      intro ⟨a, k⟩
      dsimp only [InitPAlg.totalFold]
      rw [cfg.1.fold_beta]
      dsimp only [InitPAlg.totalAlg, liftSigma, PolyF.map, casesC, pullbackCases]
      exact sigma_cast_symm P
        (cfg.constr_ok ⟨a, fun b => (cfg.1.totalFold (fun z => P (cfg.forward z)) casesC (k b)).1⟩)
        (casesD a _ _)
    exact h₁.trans (cfg.repair_by_instantiation (cfg.2.totalAlg P casesD) x)
  exact elim_eq_of_sigma_eq cfg.forward P hPair
    (cfg.1.totalFold_fst (fun c => P (cfg.forward c)) casesC x)
    (cfg.2.totalFold_fst P casesD (cfg.forward x))

end AlgConfig

/-! ## 4. Polynomial Coalgebras (`PCoalg`), Finality (`FinalPCoalg`) & `CoalgConfig` -/

/-- Polynomial `P`-coalgebra `X → PolyF A B X`. -/
structure PCoalg (A : Type u) (B : A → Type v) (X : Type w) where
  out : X → PolyF A B X

namespace PCoalg

abbrev shape {A : Type u} {B : A → Type v} {X : Type w} (γ : PCoalg A B X) (x : X) : A :=
  (γ.out x).1

abbrev pos {A : Type u} {B : A → Type v} {X : Type w}
    (γ : PCoalg A B X) (x : X) : B (γ.shape x) → X :=
  (γ.out x).2

theorem out_eq_mk {A : Type u} {B : A → Type v} {X : Type w} (γ : PCoalg A B X) (x : X) :
    γ.out x = ⟨γ.shape x, γ.pos x⟩ := by
  rcases h : γ.out x with ⟨a, k⟩
  dsimp only [shape, pos]
  rw [h]

end PCoalg

/-- One-step polynomial bisimulation operator (`BisimStep`). -/
def BisimStep {A : Type u} {B : A → Type v} {X : Type w}
    (γ : PCoalg A B X) (R : X → X → Prop) (x y : X) : Prop :=
  ∃ hShape : γ.shape x = γ.shape y,
    ∀ b : B (γ.shape x), R (γ.pos x b) (γ.pos y (hShape ▸ b))

/-- Coalgebraic bisimulation `R ≤ BisimStep γ R`. -/
abbrev Bisim (A : Type u) (B : A → Type v) {X : Type w}
    (γ : PCoalg A B X) (R : X → X → Prop) : Prop :=
  ∀ {x y : X}, R x y → BisimStep γ R x y

/-- Final `P`-coalgebra (`corec`, `corec_out`, `corec_uniq`). -/
structure FinalPCoalg (A : Type u) (B : A → Type v) (C : Type w) where
  coalg : PCoalg A B C
  corec : ∀ {E : Type w}, PCoalg A B E → E → C
  corec_out : ∀ {E : Type w} (δ : PCoalg A B E) (e : E),
    coalg.out (corec δ e) = PolyF.map (corec δ) (δ.out e)
  corec_uniq : ∀ {E : Type w} (δ : PCoalg A B E) (h : E → C),
    (∀ e : E, coalg.out (h e) = PolyF.map h (δ.out e)) →
    ∀ e : E, h e = corec δ e

namespace FinalPCoalg

theorem corec_shape {A : Type u} {B : A → Type v} {C E : Type w}
    (F : FinalPCoalg A B C) (δ : PCoalg A B E) (e : E) :
    F.coalg.shape (F.corec δ e) = δ.shape e :=
  congrArg Sigma.fst (F.corec_out δ e)

private theorem polyF_snd_of_eq {A : Type u} {B : A → Type v} {E C : Type w}
    (f : E → C) {p : PolyF A B C} {q : PolyF A B E}
    (h : p = PolyF.map f q) (b : B p.1) :
    p.2 b = f (q.2 (congrArg Sigma.fst h ▸ b)) := by
  cases q with
  | mk a k =>
    cases p with
    | mk a' k' =>
      dsimp only [PolyF.map] at h
      injection h with ha hk
      subst ha
      have hkEq : k' = fun x => f (k x) := eq_of_heq hk
      dsimp only
      rw [hkEq]

private theorem polyF_mk_cast {A : Type u} {B : A → Type v} {C : Type w}
    (p q : PolyF A B C) (h : p.1 = q.1) :
    q = ⟨p.1, fun b => q.2 (h ▸ b)⟩ := by
  cases p with
  | mk ap _ =>
    cases q with
    | mk aq _ =>
      dsimp only at h
      subst h
      rfl

theorem corec_pos {A : Type u} {B : A → Type v} {C E : Type w}
    (F : FinalPCoalg A B C) (δ : PCoalg A B E) (e : E)
    (b : B (F.coalg.shape (F.corec δ e))) :
    F.coalg.pos (F.corec δ e) b = F.corec δ (δ.pos e (F.corec_shape δ e ▸ b)) :=
  polyF_snd_of_eq (F.corec δ) (F.corec_out δ e) b

theorem corec_self {A : Type u} {B : A → Type v} {C : Type w}
    (F : FinalPCoalg A B C) (c : C) : F.corec F.coalg c = c :=
  (F.corec_uniq F.coalg (fun x => x) (fun x => (PolyF.map_id (F.coalg.out x)).symm) c).symm

/-- **Constructive Span Coinduction (`FinalPCoalg.coind`, `0 Classical.choice`)**:
    Derived purely from `FinalPCoalg` via the subtype span `{ p : C × C // R p.1 p.2 }` using
    `Prop` proof irrelevance on `hShape : shape u = shape v`. -/
theorem coind {A : Type u} {B : A → Type v} {C : Type w}
    (F : FinalPCoalg A B C) (R : C → C → Prop)
    (hBisim : Bisim A B F.coalg R) {x y : C} (hxy : R x y) : x = y := by
  let Span := { p : C × C // R p.1 p.2 }
  let spanCoalg : PCoalg A B Span :=
    { out := fun ⟨⟨u, v⟩, huv⟩ =>
        let hStep := hBisim huv
        ⟨F.coalg.shape u, fun b =>
          have hShape : F.coalg.shape u = F.coalg.shape v :=
            let ⟨hs, _⟩ := hStep; hs
          have hChild : R (F.coalg.pos u b) (F.coalg.pos v (hShape ▸ b)) :=
            let ⟨hs, hp⟩ := hStep
            (Subsingleton.elim hs hShape) ▸ hp b
          ⟨(F.coalg.pos u b, F.coalg.pos v (hShape ▸ b)), hChild⟩⟩ }
  have hFst : ∀ s : Span, s.1.1 = F.corec spanCoalg s :=
    F.corec_uniq spanCoalg (fun s => s.1.1) (fun ⟨⟨u, _⟩, _⟩ => F.coalg.out_eq_mk u)
  have hSnd : ∀ s : Span, s.1.2 = F.corec spanCoalg s := by
    apply F.corec_uniq spanCoalg (fun s => s.1.2)
    rintro ⟨⟨u, v⟩, huv⟩
    have hShape : F.coalg.shape u = F.coalg.shape v :=
      let ⟨hs, _⟩ := hBisim huv; hs
    exact polyF_mk_cast (F.coalg.out u) (F.coalg.out v) hShape
  exact (hFst ⟨(x, y), hxy⟩).trans (hSnd ⟨(x, y), hxy⟩).symm

end FinalPCoalg

/-- Coalgebra configuration between carriers `C` and `D` (`arXiv:2610.36669v1` Definition 4.12). -/
abbrev CoalgConfig (A : Type u) (B : A → Type v) (C D : Type w) :=
  FinalPCoalg A B C × FinalPCoalg A B D

namespace CoalgConfig

abbrev forward {A : Type u} {B : A → Type v} {C D : Type w} (cfg : CoalgConfig A B C D) : C → D :=
  cfg.2.corec cfg.1.coalg

abbrev backward {A : Type u} {B : A → Type v} {C D : Type w} (cfg : CoalgConfig A B C D) : D → C :=
  cfg.1.corec cfg.2.coalg

theorem destr_ok {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : CoalgConfig A B C D) (c : C) :
    cfg.2.coalg.out (cfg.forward c) = PolyF.map cfg.forward (cfg.1.coalg.out c) :=
  cfg.2.corec_out cfg.1.coalg c

theorem destr_shape_ok {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : CoalgConfig A B C D) (c : C) :
    cfg.2.coalg.shape (cfg.forward c) = cfg.1.coalg.shape c :=
  cfg.2.corec_shape cfg.1.coalg c

/-- **Proposition 4.19(3) (`corec_ok`)**:
    Corecursing into `C` followed by `cfg.forward` equals corecursing the same seed coalgebra `δ`
    directly into `D`. -/
theorem corec_ok {A : Type u} {B : A → Type v} {C D E : Type w}
    (cfg : CoalgConfig A B C D) (δ : PCoalg A B E) (e : E) :
    cfg.forward (cfg.1.corec δ e) = cfg.2.corec δ e := by
  apply cfg.2.corec_uniq δ (fun x => cfg.forward (cfg.1.corec δ x))
  intro x
  rw [cfg.destr_ok, cfg.1.corec_out, PolyF.map_comp]

theorem backward_forward {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : CoalgConfig A B C D) (c : C) : cfg.backward (cfg.forward c) = c := by
  let symCfg : CoalgConfig A B D C := (cfg.2, cfg.1)
  exact (symCfg.corec_ok cfg.1.coalg c).trans (cfg.1.corec_self c)

theorem forward_backward {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : CoalgConfig A B C D) (d : D) : cfg.forward (cfg.backward d) = d :=
  (cfg.corec_ok cfg.2.coalg d).trans (cfg.2.corec_self d)

abbrev pushRel {C D : Type w} (φ : C → D) (R : C → C → Prop) (d₁ d₂ : D) : Prop :=
  ∃ c₁ c₂ : C, φ c₁ = d₁ ∧ φ c₂ = d₂ ∧ R c₁ c₂

theorem pushRel_step {C D : Type w} (φ : C → D) (R : C → C → Prop) {x y : C} (r : R x y) :
    pushRel φ R (φ x) (φ y) :=
  ⟨x, y, rfl, rfl, r⟩

private theorem cast_trans_eq {A : Type u} {B : A → Type v}
    {a₁ a₂ a₃ a₄ : A} (h₁₂ : a₁ = a₂) (h₂₄ : a₂ = a₄) (h₁₃ : a₁ = a₃) (h₃₄ : a₃ = a₄)
    (b : B a₁) :
    h₃₄ ▸ (h₁₃ ▸ b) = h₂₄ ▸ (h₁₂ ▸ b) := by
  subst h₁₂; subst h₂₄; subst h₁₃
  have h : h₃₄ = rfl := Subsingleton.elim _ _
  rw [h]

theorem pushRel_isBisim {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : CoalgConfig A B C D) (R : C → C → Prop) (hB : Bisim A B cfg.1.coalg R) :
    Bisim A B cfg.2.coalg (pushRel cfg.forward R) := by
  rintro d₁ d₂ ⟨c₁, c₂, rfl, rfl, hrc⟩
  obtain ⟨hShapeC, hPosC⟩ := hB hrc
  have hs₁ := cfg.destr_shape_ok c₁
  have hs₂ := cfg.destr_shape_ok c₂
  have hShapeD : cfg.2.coalg.shape (cfg.forward c₁) = cfg.2.coalg.shape (cfg.forward c₂) :=
    hs₁.trans (hShapeC.trans hs₂.symm)
  refine ⟨hShapeD, fun b => ?_⟩
  let b₁ : B (cfg.1.coalg.shape c₁) := hs₁ ▸ b
  have hp₁ := cfg.2.corec_pos cfg.1.coalg c₁ b
  have hp₂ := cfg.2.corec_pos cfg.1.coalg c₂ (hShapeD ▸ b)
  have hbEq : (hs₂ ▸ (hShapeD ▸ b)) = (hShapeC ▸ b₁) :=
    cast_trans_eq hs₁ hShapeC hShapeD hs₂ b
  refine ⟨cfg.1.coalg.pos c₁ b₁, cfg.1.coalg.pos c₂ (hShapeC ▸ b₁), hp₁.symm, ?_, hPosC b₁⟩
  rw [hp₂, hbEq]

/-- **Proposition 4.19(4) (`coind_ok`)**:
    Coinduction on `C` pushed along `cfg.forward` agrees with `D`-side coinduction on the
    pushed-forward bisimulation `pushRel cfg.forward R`. -/
theorem coind_ok {A : Type u} {B : A → Type v} {C D : Type w}
    (cfg : CoalgConfig A B C D) (R : C → C → Prop) (hB : Bisim A B cfg.1.coalg R)
    {x y : C} (r : R x y) :
    congrArg cfg.forward (cfg.1.coind R hB r) =
      cfg.2.coind (pushRel cfg.forward R) (cfg.pushRel_isBisim R hB)
        (pushRel_step cfg.forward R r) :=
  Subsingleton.elim _ _

theorem corec_rel {A : Type u} {B : A → Type v} {C D E : Type w}
    (cfg : CoalgConfig A B C D) (δ : PCoalg A B E) :
    Parametricity.Rel.arr Eq (Parametricity.Rel.graph cfg.forward)
      (cfg.1.corec δ) (cfg.2.corec δ) := by
  rintro e _ rfl
  exact cfg.corec_ok δ e

end CoalgConfig

namespace AlgConfig
open Parametricity
variable {A : Type u} {B : A → Type v} {C D Y : Type w}

/-- Register this as an operation bridge when the result algebra is shared. -/
theorem fold_rel (cfg : AlgConfig A B C D) (γ : PAlg A B Y) :
    Rel.arr (Rel.graph cfg.forward) Eq (cfg.1.fold γ) (cfg.2.fold γ) := by
  rintro x _ rfl
  exact cfg.repair_by_instantiation γ x

/-- The inverse computation is available for contravariant positions. -/
def inverseMap (cfg : AlgConfig A B C D) : HasM3 (Rel.graph cfg.forward).inv where
  map := cfg.backward
  g2a y x h := by subst x; exact cfg.forward_backward y
  g2b y x h := by change cfg.forward x = y at h; subst y; exact cfg.backward_forward x

end AlgConfig
end Transport
