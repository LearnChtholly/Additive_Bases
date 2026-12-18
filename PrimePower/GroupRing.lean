module

/-
  PrimePower/GroupRing.lean
  Formalization of Proposition 2.1 (`prop:dp`) and its group-ring / additive-basis corollaries
  for finite abelian p-groups:
  - `PGroupModel`, `groupNilpDeg`, `modPReduction`, `IsDirectSumBasis`
  - Truncated polynomial algebra `TruncPoly p lvl` and ring isomorphism
    `groupRingEquivTruncPoly : AddMonoidAlgebra (ZMod p) (PGroupModel p lvl) ≃+* TruncPoly p lvl`
  - `sigmaG` and `groupRing_prod_eq_coeff_smul_sigma` (Proposition `prop:dp`)
  - `additive_basis_of_groupRing_prod` and `additive_basis_of_divPow_prod_ne_zero`.
-/
public import PrimePower.DividedPower
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace AdditiveBases.PrimePower

/-! ### Section 1: Finite abelian `p`-group model, mod-`p` reduction, and direct-sum bases -/

section PGroup

/-- Model of a finite abelian `p`-group `⊕_{i : Fin N₁} ℤ / p^{lvl i} ℤ`. -/
abbrev PGroupModel (p : ℕ) {N₁ : ℕ} (lvl : Fin N₁ → ℕ) : Type :=
  ∀ i : Fin N₁, ZMod (p ^ lvl i)

/-- Nilpotency degree `N_G = ∑ i, (p ^ lvl i - 1)` of the augmentation ideal of `𝔽_p[G]`. -/
def groupNilpDeg (p : ℕ) {N₁ : ℕ} (lvl : Fin N₁ → ℕ) : ℕ :=
  ∑ i : Fin N₁, (p ^ lvl i - 1)

/-- Coordinatewise reduction modulo `p`: `PGroupModel p lvl →+ (Fin N₁ → ZMod p)`. -/
def modPReduction {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ} (hlvl : ∀ i, 1 ≤ lvl i) :
    PGroupModel p lvl →+ (Fin N₁ → ZMod p) where
  toFun v i :=
    ZMod.castHom (dvd_pow_self p (by have := hlvl i; omega)) (ZMod p) (v i)
  map_zero' := by
    have _ := hp.pos
    ext i
    exact map_zero (ZMod.castHom (dvd_pow_self p (by have := hlvl i; omega)) (ZMod p))
  map_add' v w := by
    ext i
    exact map_add (ZMod.castHom (dvd_pow_self p (by have := hlvl i; omega)) (ZMod p)) (v i) (w i)

@[simp]
lemma modPReduction_apply {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (hlvl : ∀ i, 1 ≤ lvl i) (v : PGroupModel p lvl) (i : Fin N₁) :
    modPReduction hp hlvl v i =
      ZMod.castHom (dvd_pow_self p (by have := hlvl i; omega)) (ZMod p) (v i) := rfl

lemma modPReduction_surjective {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (hlvl : ∀ i, 1 ≤ lvl i) :
    Function.Surjective (modPReduction hp hlvl) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro w
  refine ⟨fun i => ((w i).val : ZMod (p ^ lvl i)), ?_⟩
  ext i
  rw [modPReduction_apply, map_natCast, ZMod.natCast_zmod_val]

lemma modPReduction_zsmul {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (hlvl : ∀ i, 1 ≤ lvl i) (c : ℤ) (v : PGroupModel p lvl) :
    modPReduction hp hlvl (c • v) = (c : ZMod p) • modPReduction hp hlvl v := by
  rw [map_zsmul]
  ext i
  simp [zsmul_eq_mul]

lemma modPReduction_apply_eq_natCast_val {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (hlvl : ∀ i, 1 ≤ lvl i) (v : PGroupModel p lvl) (i : Fin N₁) :
    modPReduction hp hlvl v i = ((v i).val : ZMod p) := by
  have : NeZero (p ^ lvl i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcast : ((v i).val : ZMod (p ^ lvl i)) = v i := ZMod.natCast_zmod_val (v i)
  simp only [modPReduction_apply]
  conv_lhs => rw [← hcast]
  rw [map_natCast]

/-- A tuple `v : Fin N₁ → G` is a direct-sum basis of `G` if `G ≅ ⊕_a ℤ / d_a ℤ` (`d_a > 1`)
    via an additive equivalence sending the standard generators to `v`. When `G` is a
    `PGroupModel`, the ambient group is already a finite abelian `p`-group; the abstract
    cyclic moduli `d a` are only a decomposition witness for this same group. -/
def IsDirectSumBasis {G : Type*} [AddCommGroup G] {N₁ : ℕ} (v : Fin N₁ → G) : Prop :=
  ∃ (d : Fin N₁ → ℕ) (_ : ∀ a, 1 < d a) (φ : (∀ a, ZMod (d a)) ≃+ G),
    ∀ a, φ (Pi.single a 1) = v a

/-- Any `Module.Basis` of `(ZMod (p ^ k))^n` is a direct-sum basis when `p` is prime and `k ≥ 1`. -/
lemma isDirectSumBasis_of_moduleBasis {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (b : Module.Basis (Fin n) (ZMod (p ^ k)) (Fin n → ZMod (p ^ k))) :
    IsDirectSumBasis b := by
  refine ⟨fun _ => p ^ k, fun _ => Nat.one_lt_pow (by omega) hp.one_lt,
    b.equivFun.symm.toAddEquiv, fun a => ?_⟩
  change b.equivFun.symm (Pi.single a 1) = b a
  simp

/-- General helper: `n` vectors spanning an `n`-dimensional vector space over a division ring `K`
    are linearly independent. -/
lemma linIndep_of_span_top {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {n : ℕ} (hdim : Module.finrank K V = n) (u : Fin n → V)
    (hspan : Submodule.span K (Set.range u) = ⊤) :
    LinearIndependent K u := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change n = Module.finrank K (Submodule.span K (Set.range u))
  rw [hspan, finrank_top, hdim]

/-- The mod-`p` reductions of any direct-sum basis of `PGroupModel p lvl` are linearly
    independent over `ZMod p`. -/
lemma isDirectSumBasis_modP_li {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (hlvl : ∀ i, 1 ≤ lvl i) {v : Fin N₁ → PGroupModel p lvl} (hv : IsDirectSumBasis v) :
    LinearIndependent (ZMod p) (fun a => modPReduction hp hlvl (v a)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hv with ⟨d, hd, φ, hφ⟩
  have hspan : Submodule.span (ZMod p) (Set.range fun a => modPReduction hp hlvl (v a)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨x, rfl⟩ := modPReduction_surjective hp hlvl w
    let y : ∀ a, ZMod (d a) := φ.symm x
    have hy_sum : y = ∑ a : Fin N₁, (y a).val • Pi.single a (1 : ZMod (d a)) := by
      ext b
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · have : NeZero (d b) := ⟨by have := hd b; omega⟩
        simp [nsmul_eq_mul]
      · intro a _ hab
        simp [hab]
      · intro hnot
        exact absurd (Finset.mem_univ b) hnot
    have hx_sum : x = ∑ a : Fin N₁, (y a).val • v a := by
      calc x = φ y := (φ.apply_symm_apply x).symm
        _ = φ (∑ a : Fin N₁, (y a).val • Pi.single a (1 : ZMod (d a))) := by
            conv_lhs => rw [hy_sum]
        _ = ∑ a : Fin N₁, (y a).val • φ (Pi.single a (1 : ZMod (d a))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact map_nsmul φ _ _
        _ = ∑ a : Fin N₁, (y a).val • v a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hφ a]
    have hw_sum : modPReduction hp hlvl x =
        ∑ a : Fin N₁, ((y a).val : ZMod p) • modPReduction hp hlvl (v a) := by
      rw [hx_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [hw_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact linIndep_of_span_top (Module.finrank_fin_fun (ZMod p))
    (fun a => modPReduction hp hlvl (v a)) hspan

end PGroup

/-! ### Section 2: Truncated polynomial algebra `TruncPoly p lvl` and `𝔽_p[G] ≃+* TruncPoly` -/

/-- The truncated polynomial algebra `𝔽_p[t_1, ..., t_{N₁}] / (t_i^{p^{lvl i}})` represented
    directly by its coefficient map on bounded exponent tuples. -/
@[ext]
structure TruncPoly (p : ℕ) {N₁ : ℕ} (lvl : Fin N₁ → ℕ) where
  coeff : (∀ i : Fin N₁, Fin (p ^ lvl i)) → ZMod p

namespace TruncPoly

section Algebra

variable {p N₁ : ℕ} {lvl : Fin N₁ → ℕ}

/-- Componentwise `≤` finset of exponent tuples below `e`. -/
def leSet (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) : Finset (∀ i : Fin N₁, Fin (p ^ lvl i)) :=
  Finset.univ.filter fun f => ∀ i, (f i).1 ≤ (e i).1

/-- Componentwise subtraction `e - f` (valid in `Fin (p ^ lvl i)`). -/
def subExp (e f : ∀ i : Fin N₁, Fin (p ^ lvl i)) : ∀ i : Fin N₁, Fin (p ^ lvl i) :=
  fun i => ⟨(e i).1 - (f i).1, lt_of_le_of_lt (Nat.sub_le _ _) (e i).2⟩

/-- Componentwise addition `f + g` given a componentwise bound `∀ i, (f i).1 + (g i).1 < p ^ lvl i`. -/
def addExp (f g : ∀ i : Fin N₁, Fin (p ^ lvl i))
    (h : ∀ i, (f i).1 + (g i).1 < p ^ lvl i) : ∀ i : Fin N₁, Fin (p ^ lvl i) :=
  fun i => ⟨(f i).1 + (g i).1, h i⟩

/-- Componentwise addition with fallback `f` on overflow coordinates. -/
def addExpFallback (f g : ∀ i : Fin N₁, Fin (p ^ lvl i)) : ∀ i : Fin N₁, Fin (p ^ lvl i) :=
  fun i => if h : (f i).1 + (g i).1 < p ^ lvl i then ⟨(f i).1 + (g i).1, h⟩ else f i

lemma mem_leSet_iff (e f : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    f ∈ leSet e ↔ ∀ i, (f i).1 ≤ (e i).1 := by
  simp [leSet]

instance : Zero (TruncPoly p lvl) := ⟨⟨fun _ => 0⟩⟩
instance : Add (TruncPoly p lvl) := ⟨fun a b => ⟨fun e => a.coeff e + b.coeff e⟩⟩
instance : Neg (TruncPoly p lvl) := ⟨fun a => ⟨fun e => -a.coeff e⟩⟩
instance : Sub (TruncPoly p lvl) := ⟨fun a b => ⟨fun e => a.coeff e - b.coeff e⟩⟩
instance : SMul (ZMod p) (TruncPoly p lvl) := ⟨fun r a => ⟨fun e => r * a.coeff e⟩⟩
instance : Mul (TruncPoly p lvl) :=
  ⟨fun a b => ⟨fun e => ∑ f ∈ leSet e, a.coeff f * b.coeff (subExp e f)⟩⟩

@[simp] lemma zero_coeff (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (0 : TruncPoly p lvl).coeff e = 0 := rfl
@[simp] lemma add_coeff (a b : TruncPoly p lvl) (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (a + b).coeff e = a.coeff e + b.coeff e := rfl
@[simp] lemma neg_coeff (a : TruncPoly p lvl) (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (-a).coeff e = -a.coeff e := rfl
@[simp] lemma sub_coeff (a b : TruncPoly p lvl) (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (a - b).coeff e = a.coeff e - b.coeff e := rfl
@[simp] lemma smul_coeff (r : ZMod p) (a : TruncPoly p lvl) (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (r • a).coeff e = r * a.coeff e := rfl
lemma mul_coeff (a b : TruncPoly p lvl) (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (a * b).coeff e = ∑ f ∈ leSet e, a.coeff f * b.coeff (subExp e f) := rfl

lemma mul_assoc_aux (a b c : TruncPoly p lvl) : (a * b) * c = a * (b * c) := by
  ext e
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ x ∈ leSet e, ∑ f ∈ leSet x, a.coeff f * b.coeff (subExp x f) * c.coeff (subExp e x)
      = ∑ q ∈ (leSet e).sigma (fun x => leSet x),
          a.coeff q.2 * b.coeff (subExp q.1 q.2) * c.coeff (subExp e q.1) := by
        rw [Finset.sum_sigma']
    _ = ∑ q ∈ (leSet e).sigma (fun f => leSet (subExp e f)),
          a.coeff q.1 * (b.coeff q.2 * c.coeff (subExp (subExp e q.1) q.2)) := by
        refine Finset.sum_nbij'
          (fun q : Σ _ : (∀ i, Fin (p ^ lvl i)), (∀ i, Fin (p ^ lvl i)) =>
            (⟨q.2, subExp q.1 q.2⟩ : Σ _ : (∀ i, Fin (p ^ lvl i)), (∀ i, Fin (p ^ lvl i))))
          (fun q : Σ _ : (∀ i, Fin (p ^ lvl i)), (∀ i, Fin (p ^ lvl i)) =>
            (⟨addExpFallback q.1 q.2, q.1⟩ :
              Σ _ : (∀ i, Fin (p ^ lvl i)), (∀ i, Fin (p ^ lvl i))))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨x, f⟩ hq
          simp only [Finset.mem_sigma, mem_leSet_iff, subExp] at hq ⊢
          refine ⟨fun i => le_trans (hq.2 i) (hq.1 i), fun i => ?_⟩
          have hx := hq.1 i
          have hf := hq.2 i
          omega
        · rintro ⟨f, g⟩ hq
          simp only [Finset.mem_sigma, mem_leSet_iff, subExp] at hq ⊢
          have hlt : ∀ i, (f i).1 + (g i).1 < p ^ lvl i := fun i => by
            have hf := hq.1 i
            have hg := hq.2 i
            have he := (e i).2
            omega
          refine ⟨fun i => ?_, fun i => ?_⟩
          · simp only [addExpFallback, hlt i, ↓reduceDIte]
            have hf := hq.1 i
            have hg := hq.2 i
            omega
          · simp only [addExpFallback, hlt i, ↓reduceDIte]
            exact Nat.le_add_right _ _
        · rintro ⟨x, f⟩ hq
          simp only [Finset.mem_sigma, mem_leSet_iff] at hq
          have hlt : ∀ i, (f i).1 + ((x i).1 - (f i).1) < p ^ lvl i := fun i => by
            have hf := hq.2 i
            have hx := (x i).2
            omega
          refine Sigma.ext (funext fun i => Fin.ext ?_) (heq_of_eq rfl)
          simp only [addExpFallback, subExp, hlt i, ↓reduceDIte]
          exact Nat.add_sub_of_le (hq.2 i)
        · rintro ⟨f, g⟩ hq
          simp only [Finset.mem_sigma, mem_leSet_iff, subExp] at hq
          have hlt : ∀ i, (f i).1 + (g i).1 < p ^ lvl i := fun i => by
            have hf := hq.1 i
            have hg := hq.2 i
            have he := (e i).2
            omega
          refine Sigma.ext rfl (heq_of_eq (funext fun i => Fin.ext ?_))
          simp only [subExp, addExpFallback, hlt i, ↓reduceDIte]
          exact Nat.add_sub_cancel_left _ _
        · rintro ⟨x, f⟩ hq
          simp only [Finset.mem_sigma, mem_leSet_iff] at hq
          have hsub : subExp (subExp e f) (subExp x f) = subExp e x := by
            ext i
            simp only [subExp]
            have hf := hq.2 i
            have hx := hq.1 i
            omega
          rw [hsub, mul_assoc]
    _ = ∑ f ∈ leSet e, ∑ g ∈ leSet (subExp e f),
          a.coeff f * (b.coeff g * c.coeff (subExp (subExp e f) g)) := by
        symm
        exact Finset.sum_sigma' (leSet e) (fun f => leSet (subExp e f))
          (fun f g => a.coeff f * (b.coeff g * c.coeff (subExp (subExp e f) g)))

lemma mul_comm_aux (a b : TruncPoly p lvl) : a * b = b * a := by
  ext e
  simp only [mul_coeff]
  refine Finset.sum_nbij' (subExp e) (subExp e) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_leSet_iff] at hf ⊢
    intro i; exact Nat.sub_le _ _
  · intro f hf
    rw [mem_leSet_iff] at hf ⊢
    intro i; exact Nat.sub_le _ _
  · intro f hf
    rw [mem_leSet_iff] at hf
    ext i
    exact Nat.sub_sub_self (hf i)
  · intro f hf
    rw [mem_leSet_iff] at hf
    ext i
    exact Nat.sub_sub_self (hf i)
  · intro f hf
    rw [mem_leSet_iff] at hf
    have hsub : subExp e (subExp e f) = f := by
      ext i; exact Nat.sub_sub_self (hf i)
    rw [hsub, mul_comm]

/-- Monomial basis element `∏ i, t_i^{e_i}` in `TruncPoly p lvl`. -/
def monom (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) : TruncPoly p lvl :=
  ⟨fun f => if f = e then 1 else 0⟩

@[simp] lemma monom_coeff (e f : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (monom e : TruncPoly p lvl).coeff f = if f = e then 1 else 0 := rfl

lemma monom_mul_monom (e₁ e₂ : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (monom e₁ : TruncPoly p lvl) * monom e₂ =
      if h : ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i then
        monom (addExp e₁ e₂ h)
      else 0 := by
  ext e
  simp only [mul_coeff]
  by_cases h : ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i
  · rw [dite_eq_left_of_eq_true (eq_true h), monom_coeff]
    by_cases he : e = addExp e₁ e₂ h
    · subst he
      have hmem : e₁ ∈ leSet (addExp e₁ e₂ h) := by
        rw [mem_leSet_iff]; intro i; exact Nat.le_add_right _ _
      rw [ite_eq_left rfl, Finset.sum_eq_single e₁]
      · have hsub : subExp (addExp e₁ e₂ h) e₁ = e₂ := by
          ext i; simp [subExp, addExp]
        simp [hsub]
      · intro f _ hf; simp [hf]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [mem_leSet_iff] at hf
      by_cases hf1 : f = e₁
      · subst hf1
        have hne : subExp e f ≠ e₂ := by
          intro hsub
          apply he
          ext i
          have hi := congrArg (fun g : ∀ j, Fin (p ^ lvl j) => (g i).1) hsub
          simp only [subExp] at hi
          have hfi := hf i
          simp only [addExp]
          omega
        simp [hne]
      · simp [hf1]
  · rw [dite_eq_right_of_eq_false (eq_false h), zero_coeff]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [mem_leSet_iff] at hf
    by_cases hf1 : f = e₁
    · subst hf1
      have hne : subExp e f ≠ e₂ := by
        intro hsub
        apply h
        intro i
        have hi := congrArg (fun g : ∀ j, Fin (p ^ lvl j) => (g i).1) hsub
        simp only [subExp] at hi
        have hfi := hf i
        have hei := (e i).2
        omega
      simp [hne]
    · simp [hf1]

/-- Total exponent degree of a monomial `e : ∀ i, Fin (p ^ lvl i)`. -/
def expDeg (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) : ℕ :=
  ∑ i : Fin N₁, (e i).1

lemma expDeg_le_groupNilpDeg (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    expDeg e ≤ groupNilpDeg p lvl := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := (e i).2
  omega

/-- `IsDegAtLeast d a` holds when every monomial of total degree `< d` has zero coefficient in `a`. -/
def IsDegAtLeast (d : ℕ) (a : TruncPoly p lvl) : Prop :=
  ∀ e : ∀ i : Fin N₁, Fin (p ^ lvl i), expDeg e < d → a.coeff e = 0

lemma IsDegAtLeast.zero (d : ℕ) : IsDegAtLeast d (0 : TruncPoly p lvl) := fun _ _ => rfl

lemma IsDegAtLeast.add {d : ℕ} {a b : TruncPoly p lvl}
    (ha : IsDegAtLeast d a) (hb : IsDegAtLeast d b) : IsDegAtLeast d (a + b) := fun e he => by
  simp [ha e he, hb e he]

lemma IsDegAtLeast.sub {d : ℕ} {a b : TruncPoly p lvl}
    (ha : IsDegAtLeast d a) (hb : IsDegAtLeast d b) : IsDegAtLeast d (a - b) := fun e he => by
  simp [ha e he, hb e he]

lemma IsDegAtLeast.smul {d : ℕ} (r : ZMod p) {a : TruncPoly p lvl}
    (ha : IsDegAtLeast d a) : IsDegAtLeast d (r • a) := fun e he => by
  simp [ha e he]

lemma IsDegAtLeast.mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {a : TruncPoly p lvl}
    (ha : IsDegAtLeast d₂ a) : IsDegAtLeast d₁ a := fun e he =>
  ha e (lt_of_lt_of_le he h)

lemma IsDegAtLeast.mul {d₁ d₂ : ℕ} {a b : TruncPoly p lvl}
    (ha : IsDegAtLeast d₁ a) (hb : IsDegAtLeast d₂ b) :
    IsDegAtLeast (d₁ + d₂) (a * b) := by
  intro e he
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun f hf => ?_
  rw [mem_leSet_iff] at hf
  have hdeg : expDeg f + expDeg (subExp e f) = expDeg e := by
    simp only [expDeg, subExp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Nat.add_sub_of_le (hf i)
  by_cases h1 : expDeg f < d₁
  · rw [ha f h1, zero_mul]
  · have h2 : expDeg (subExp e f) < d₂ := by omega
    rw [hb (subExp e f) h2, mul_zero]

lemma IsDegAtLeast.eq_zero_of_lt {d : ℕ} {a : TruncPoly p lvl}
    (ha : IsDegAtLeast d a) (hd : groupNilpDeg p lvl < d) : a = 0 := by
  ext e
  exact ha e (lt_of_le_of_lt (expDeg_le_groupNilpDeg e) hd)

section NeZero

variable [NeZero p]

lemma pow_pos_lvl (i : Fin N₁) : 0 < p ^ lvl i :=
  pow_pos (NeZero.pos p) (lvl i)

instance (i : Fin N₁) : NeZero (p ^ lvl i) := ⟨(pow_pos_lvl i).ne'⟩

instance : One (TruncPoly p lvl) :=
  ⟨⟨fun e => if e = (0 : ∀ i, Fin (p ^ lvl i)) then 1 else 0⟩⟩

@[simp] lemma one_coeff (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (1 : TruncPoly p lvl).coeff e = if e = 0 then 1 else 0 := rfl

lemma one_mul_aux (a : TruncPoly p lvl) : (1 : TruncPoly p lvl) * a = a := by
  ext e
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single (0 : ∀ i, Fin (p ^ lvl i))]
  · have hsub : subExp e 0 = e := by ext i; simp [subExp]
    simp [hsub]
  · intro f _ hf; simp [hf]
  · intro hnot
    exact absurd ((mem_leSet_iff e 0).mpr fun i => Nat.zero_le _) hnot

instance : CommRing (TruncPoly p lvl) where
  add_assoc a b c := by ext e; exact add_assoc _ _ _
  zero_add a := by ext e; exact zero_add _
  add_zero a := by ext e; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext e; exact neg_add_cancel _
  add_comm a b := by ext e; exact add_comm _ _
  sub_eq_add_neg a b := by ext e; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext e; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext e; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext e; simp [mul_coeff]
  mul_zero a := by ext e; simp [mul_coeff]
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one a := by rw [mul_comm_aux, one_mul_aux]
  mul_comm := mul_comm_aux

def algebraMapHom : ZMod p →+* TruncPoly p lvl where
  toFun r := r • 1
  map_one' := by ext e; simp
  map_mul' r s := by
    ext e; simp only [smul_coeff, one_coeff, mul_coeff]
    rw [Finset.sum_eq_single (0 : ∀ i, Fin (p ^ lvl i))]
    · have hsub : subExp e 0 = e := by ext i; simp [subExp]
      rw [hsub]
      by_cases h : e = 0 <;> simp [h]
    · intro f _ hf; simp [hf]
    · intro hnot
      exact absurd ((mem_leSet_iff e 0).mpr fun i => Nat.zero_le _) hnot
  map_zero' := by ext e; simp
  map_add' r s := by
    ext e; by_cases h : e = 0 <;> simp [h]

instance : Algebra (ZMod p) (TruncPoly p lvl) where
  algebraMap := algebraMapHom
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    ext e
    simp only [smul_coeff, mul_coeff, algebraMapHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, one_coeff]
    rw [Finset.sum_eq_single (0 : ∀ i, Fin (p ^ lvl i))]
    · have hsub : subExp e 0 = e := by ext i; simp [subExp]
      simp [hsub]
    · intro f _ hf; simp [hf]
    · intro hnot
      exact absurd ((mem_leSet_iff e 0).mpr fun i => Nat.zero_le _) hnot

@[simp] lemma algebraMap_coeff (r : ZMod p) (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (algebraMap (ZMod p) (TruncPoly p lvl) r).coeff e = if e = 0 then r else 0 := by
  change (r • (1 : TruncPoly p lvl)).coeff e = _
  by_cases h : e = 0 <;> simp [h]

@[simp] lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TruncPoly p lvl)
    (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_coeff, ih, Finset.sum_insert ha]

lemma IsDegAtLeast.sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TruncPoly p lvl)
    (hf : ∀ i ∈ s, IsDegAtLeast d (f i)) : IsDegAtLeast d (∑ i ∈ s, f i) := by
  intro e he
  rw [sum_coeff]
  exact Finset.sum_eq_zero fun i hi => hf i hi e he

instance : CharP (TruncPoly p lvl) p where
  cast_eq_zero_iff n := by
    have hcast : ((n : ℕ) : TruncPoly p lvl) = (n : ZMod p) • (1 : TruncPoly p lvl) := by
      rw [Algebra.smul_def, map_natCast, mul_one]
    constructor
    · intro hn
      have h0 := congrArg (fun a : TruncPoly p lvl => a.coeff 0) hn
      rw [hcast, smul_coeff, one_coeff, ite_eq_left rfl, mul_one, zero_coeff] at h0
      exact (ZMod.natCast_eq_zero_iff n p).mp h0
    · intro hpn
      rw [hcast, (ZMod.natCast_eq_zero_iff n p).mpr hpn, zero_smul]

@[simp] lemma monom_zero : (monom (0 : ∀ i : Fin N₁, Fin (p ^ lvl i)) : TruncPoly p lvl) = 1 := by
  ext f; simp

/-- Coordinate variable `t_i` in `TruncPoly p lvl` (equals `0` when `p ^ lvl i = 1`). -/
def tVar (i : Fin N₁) : TruncPoly p lvl :=
  if h : 1 < p ^ lvl i then
    monom (fun j => if hji : j = i then ⟨1, hji ▸ h⟩ else 0)
  else 0

lemma tVar_pow (i : Fin N₁) :
    ∀ k : ℕ, (tVar (p := p) (lvl := lvl) i) ^ k =
      if hk : k < p ^ lvl i then
        monom (fun j => if hji : j = i then ⟨k, hji ▸ hk⟩ else 0)
      else 0
  | 0 => by
      have h0 : 0 < p ^ lvl i := pow_pos_lvl i
      rw [pow_zero, dite_eq_left_of_eq_true (eq_true h0), ← monom_zero]
      congr 1
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  | k + 1 => by
      rw [pow_succ, tVar_pow i k]
      by_cases hk : k < p ^ lvl i
      · rw [dite_eq_left_of_eq_true (eq_true hk)]
        by_cases h1 : 1 < p ^ lvl i
        · have hvar : tVar (p := p) (lvl := lvl) i =
              monom (fun j => if hji : j = i then ⟨1, hji ▸ h1⟩ else 0) := by
            simp [tVar, h1]
          rw [hvar, monom_mul_monom]
          by_cases hk1 : k + 1 < p ^ lvl i
          · have hall : ∀ j,
                (if hji : j = i then (⟨k, hji ▸ hk⟩ : Fin (p ^ lvl j)).1 else 0) +
                (if hji : j = i then (⟨1, hji ▸ h1⟩ : Fin (p ^ lvl j)).1 else 0) < p ^ lvl j := by
              intro j
              by_cases hj : j = i
              · subst hj; simpa using hk1
              · simp [hj, pow_pos_lvl j]
            split_ifs with hall'
            · congr 1
              ext j
              by_cases hj : j = i
              · subst hj; simp [addExp]
              · simp [addExp, hj]
            · exact absurd (fun j => by
                by_cases hj : j = i
                · subst hj; simpa using hk1
                · simp [hj, pow_pos_lvl j]) hall'
          · split_ifs with hall'
            · have hi := hall' i
              simp only [↓reduceDIte] at hi
              omega
            · rfl
        · have hp1 : p ^ lvl i = 1 := by have := pow_pos_lvl (p := p) (lvl := lvl) i; omega
          have hk0 : k = 0 := by omega
          subst hk0
          have hvar0 : tVar (p := p) (lvl := lvl) i = 0 := by simp [tVar, h1]
          rw [hvar0, mul_zero, dite_eq_right_of_eq_false (eq_false (by omega))]
      · rw [dite_eq_right_of_eq_false (eq_false hk), zero_mul,
          dite_eq_right_of_eq_false (eq_false (by omega))]

@[simp]
lemma tVar_pow_eq_zero (i : Fin N₁) :
    (tVar (p := p) (lvl := lvl) i) ^ (p ^ lvl i) = 0 := by
  rw [tVar_pow, dite_eq_right_of_eq_false (eq_false (lt_irrefl _))]

lemma prod_tVar_pow (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    (∏ i : Fin N₁, (tVar (p := p) (lvl := lvl) i) ^ (e i).1) = monom e := by
  have hprod : ∀ s : Finset (Fin N₁),
      (∏ i ∈ s, (tVar (p := p) (lvl := lvl) i) ^ (e i).1) =
        monom (fun j => if j ∈ s then e j else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty, ← monom_zero]
        congr 1
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, tVar_pow, dite_eq_left_of_eq_true (eq_true (e a).2),
          monom_mul_monom]
        have hall : ∀ j,
            (if hja : j = a then (⟨(e a).1, hja ▸ (e a).2⟩ : Fin (p ^ lvl j)).1 else 0) +
            (if j ∈ s then (e j).1 else 0) < p ^ lvl j := by
          intro j
          by_cases hj : j = a
          · subst hj; simp [ha, (e j).2]
          · by_cases hjs : j ∈ s
            · simp [hj, hjs, (e j).2]
            · simp [hj, hjs, pow_pos_lvl j]
        split_ifs with hall'
        · congr 1
          ext j
          by_cases hj : j = a
          · subst hj; simp [addExp, ha]
          · by_cases hjs : j ∈ s
            · simp [addExp, hj, hjs]
            · simp [addExp, hj, hjs]
        · exact absurd (fun j => by
            by_cases hj : j = a
            · subst hj; simp [ha, (e j).2]
            · by_cases hjs : j ∈ s
              · simp [hj, hjs, (e j).2]
              · simp [hj, hjs, pow_pos_lvl j]) hall'
  simpa using hprod Finset.univ

lemma eq_sum_monom (a : TruncPoly p lvl) :
    a = ∑ e : ∀ i : Fin N₁, Fin (p ^ lvl i), a.coeff e • monom e := by
  ext f
  rw [sum_coeff, Finset.sum_eq_single f]
  · simp
  · intro e _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ f) hnot

/-- Top exponent tuple `fun i => ⟨p ^ lvl i - 1, ...⟩`. -/
def topExp : ∀ i : Fin N₁, Fin (p ^ lvl i) :=
  fun i => ⟨p ^ lvl i - 1, Nat.sub_lt (pow_pos_lvl i) zero_lt_one⟩

lemma expDeg_eq_groupNilpDeg_iff (e : ∀ i : Fin N₁, Fin (p ^ lvl i)) :
    expDeg e = groupNilpDeg p lvl ↔ e = (topExp : ∀ i : Fin N₁, Fin (p ^ lvl i)) := by
  constructor
  · intro h
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin N₁)), (e i).1 ≤ p ^ lvl i - 1 := fun i _ => by
      have := (e i).2; omega
    have hdiff : ∑ i : Fin N₁, (p ^ lvl i - 1 - (e i).1) = 0 := by
      have hsum : ∑ i : Fin N₁, (e i).1 + ∑ i : Fin N₁, (p ^ lvl i - 1 - (e i).1) =
          ∑ i : Fin N₁, (p ^ lvl i - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => Nat.add_sub_of_le (hle i hi)
      change expDeg e + _ = groupNilpDeg p lvl at hsum
      omega
    rw [Finset.sum_eq_zero_iff] at hdiff
    ext i
    have hi := hdiff i (Finset.mem_univ i)
    have hlei := hle i (Finset.mem_univ i)
    dsimp only [topExp]
    omega
  · intro h
    subst h
    rfl

/-- Top monomial `∏ i, t_i^{p^{lvl i} - 1}` corresponding to `Σ_G` in `𝔽_p[G]`. -/
def topMonom : TruncPoly p lvl :=
  monom (topExp : ∀ i : Fin N₁, Fin (p ^ lvl i))

lemma topMonom_eq_prod :
    (topMonom : TruncPoly p lvl) = ∏ i : Fin N₁, (tVar (p := p) (lvl := lvl) i) ^ (p ^ lvl i - 1) := by
  rw [topMonom, ← prod_tVar_pow]
  rfl

lemma isDegAtLeast_tVar (i : Fin N₁) :
    IsDegAtLeast 1 (tVar (p := p) (lvl := lvl) i) := by
  intro e he
  by_cases h1 : 1 < p ^ lvl i
  · simp only [tVar, h1, ↓reduceDIte, monom_coeff]
    have hne : e ≠ fun j => if hji : j = i then ⟨1, hji ▸ h1⟩ else 0 := by
      intro heq
      subst heq
      have hdeg : expDeg (fun j => if hji : j = i then (⟨1, hji ▸ h1⟩ : Fin (p ^ lvl j)) else 0) = 1 := by
        simp only [expDeg]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      omega
    exact ite_eq_right hne
  · simp [tVar, h1]

lemma one_add_tVar_pow_sub_isDegAtLeast_two (i : Fin N₁) :
    ∀ k : ℕ, IsDegAtLeast 2
      ((1 + tVar (p := p) (lvl := lvl) i) ^ k - (1 + (k : ZMod p) • tVar (p := p) (lvl := lvl) i))
  | 0 => by
      simp only [pow_zero, Nat.cast_zero, zero_smul, add_zero, sub_self]
      exact IsDegAtLeast.zero 2
  | k + 1 => by
      have ih := one_add_tVar_pow_sub_isDegAtLeast_two i k
      let t := tVar (p := p) (lvl := lvl) i
      have hid : (1 + t) ^ (k + 1) - (1 + ((k + 1 : ℕ) : ZMod p) • t) =
          (1 + t) * ((1 + t) ^ k - (1 + (k : ZMod p) • t)) + (k : ZMod p) • (t * t) := by
        rw [pow_succ', Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
      rw [hid]
      refine IsDegAtLeast.add ?_ ?_
      · have h0 : IsDegAtLeast 0 (1 + t) := fun _ h => absurd h (Nat.not_lt_zero _)
        simpa using h0.mul ih
      · exact ((isDegAtLeast_tVar i).mul (isDegAtLeast_tVar i)).smul _

/-- Evaluation map sending `x : PGroupModel p lvl` to `∏ i, (1 + t_i)^{(x i).val}` in `TruncPoly p lvl`. -/
def evalTrunc (x : PGroupModel p lvl) : TruncPoly p lvl :=
  ∏ i : Fin N₁, (1 + tVar (p := p) (lvl := lvl) i) ^ (x i).val

/-- Default componentwise addition (returns `0` on overflow coordinates) used for `fromTruncPoly`. -/
def addExpDflt (f g : ∀ i : Fin N₁, Fin (p ^ lvl i)) : ∀ i : Fin N₁, Fin (p ^ lvl i) :=
  fun i => if h : (f i).1 + (g i).1 < p ^ lvl i then ⟨(f i).1 + (g i).1, h⟩ else 0

lemma addExpDflt_eq {f g : ∀ i : Fin N₁, Fin (p ^ lvl i)}
    (h : ∀ i, (f i).1 + (g i).1 < p ^ lvl i) :
    addExpDflt f g = addExp f g h := by
  ext i
  simp [addExpDflt, addExp, h i]

end NeZero

end Algebra

end TruncPoly

/-! ### Section 3: Characteristic-`p` binomial & geometric sum identities and `groupRingEquivTruncPoly` -/

section GroupRingEquiv

lemma one_add_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    (t : R) (e : ℕ) :
    (1 + t) ^ (p ^ e) = 1 + t ^ (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul, ← pow_succ]

lemma evalTrunc_zero {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    TruncPoly.evalTrunc (p := p) (lvl := lvl) 0 = 1 := by
  intro _
  simp [TruncPoly.evalTrunc]

lemma evalTrunc_add {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (x y : PGroupModel p lvl) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    TruncPoly.evalTrunc (x + y) = TruncPoly.evalTrunc x * TruncPoly.evalTrunc y := by
  intro _
  simp only [TruncPoly.evalTrunc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  have h1t : (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) ^ (p ^ lvl i) = 1 := by
    rw [one_add_pow_prime_pow hp, TruncPoly.tVar_pow_eq_zero, add_zero]
  have hmod : ((x + y) i).val = ((x i).val + (y i).val) % (p ^ lvl i) := by
    simp [Pi.add_apply, ZMod.val_add]
  rw [hmod]
  conv_rhs => rw [← Nat.div_add_mod ((x i).val + (y i).val) (p ^ lvl i)]
  rw [pow_add, pow_mul, h1t, one_pow, one_mul]

/-- Multiplicative `MonoidHom` from `Multiplicative (PGroupModel p lvl)` to `TruncPoly p lvl`. -/
def evalTruncHom {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    Multiplicative (PGroupModel p lvl) →* TruncPoly p lvl :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  { toFun := fun x => TruncPoly.evalTrunc (Multiplicative.toAdd x)
    map_one' := evalTrunc_zero hp lvl
    map_mul' := fun x y => evalTrunc_add hp (Multiplicative.toAdd x) (Multiplicative.toAdd y) }

/-- Ring/algebra homomorphism `𝔽_p[G] →ₐ[𝔽_p] TruncPoly p lvl`. -/
def toTruncPoly {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    AddMonoidAlgebra (ZMod p) (PGroupModel p lvl) →ₐ[ZMod p] TruncPoly p lvl :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  AddMonoidAlgebra.lift (ZMod p) (TruncPoly p lvl) (PGroupModel p lvl) (evalTruncHom hp lvl)

lemma toTruncPoly_single {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (x : PGroupModel p lvl) (c : ZMod p) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    toTruncPoly hp lvl (AddMonoidAlgebra.single x c) = c • TruncPoly.evalTrunc x := by
  intro _
  simp [toTruncPoly, evalTruncHom]

lemma charP_addMonoidAlgebra {p : ℕ} (hp : p.Prime) (G : Type*) [AddCommGroup G] :
    CharP (AddMonoidAlgebra (ZMod p) G) p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun n => ?_⟩
  have hcast : ((n : ℕ) : AddMonoidAlgebra (ZMod p) G) =
      AddMonoidAlgebra.single (0 : G) (n : ZMod p) := by
    rw [← nsmul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, nsmul_eq_mul, mul_one]
  constructor
  · intro hn
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff 0) hn
    rw [hcast, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact (ZMod.natCast_eq_zero_iff n p).mp h0
  · intro hpn
    rw [hcast, (ZMod.natCast_eq_zero_iff n p).mpr hpn, AddMonoidAlgebra.single_zero]

/-- Generator `τ_i = g(e_i) - 1` in `AddMonoidAlgebra (ZMod p) (PGroupModel p lvl)`. -/
def groupRingVar (p : ℕ) {N₁ : ℕ} (lvl : Fin N₁ → ℕ) (i : Fin N₁) :
    AddMonoidAlgebra (ZMod p) (PGroupModel p lvl) :=
  AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ lvl i)) : PGroupModel p lvl) (1 : ZMod p) - 1

lemma groupRingVar_pow_eq_zero {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) (i : Fin N₁) :
    (groupRingVar p lvl i) ^ (p ^ lvl i) = 0 := by
  have : CharP (AddMonoidAlgebra (ZMod p) (PGroupModel p lvl)) p :=
    charP_addMonoidAlgebra hp _
  let e_i : PGroupModel p lvl := Pi.single i (1 : ZMod (p ^ lvl i))
  have h1 : (1 : AddMonoidAlgebra (ZMod p) (PGroupModel p lvl)) + groupRingVar p lvl i =
      AddMonoidAlgebra.single e_i (1 : ZMod p) := by
    simp [groupRingVar, e_i]
  have hpow : (AddMonoidAlgebra.single e_i (1 : ZMod p)) ^ (p ^ lvl i) = 1 := by
    have hpow_single : ∀ k : ℕ,
        (AddMonoidAlgebra.single e_i (1 : ZMod p)) ^ k =
          AddMonoidAlgebra.single (k • e_i) (1 : ZMod p) := by
      intro k
      induction k with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ k ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul', add_comm]
    rw [hpow_single]
    have h0 : (p ^ lvl i) • e_i = 0 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [e_i, nsmul_eq_mul]
      · simp [e_i, hj]
    rw [h0, ← AddMonoidAlgebra.one_def]
  have hbin := one_add_pow_prime_pow hp (groupRingVar p lvl i) (lvl i)
  rw [h1, hpow] at hbin
  calc (groupRingVar p lvl i) ^ (p ^ lvl i)
      = (1 + (groupRingVar p lvl i) ^ (p ^ lvl i)) - 1 := (add_sub_cancel_left 1 _).symm
    _ = 1 - 1 := by rw [← hbin]
    _ = 0 := sub_self 1

/-- Inverse algebra homomorphism `TruncPoly p lvl →ₐ[𝔽_p] 𝔽_p[G]` sending `t_i ↦ g(e_i) - 1`. -/
def fromTruncPoly {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    TruncPoly p lvl →ₐ[ZMod p] AddMonoidAlgebra (ZMod p) (PGroupModel p lvl) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let M : (∀ i : Fin N₁, Fin (p ^ lvl i)) → AddMonoidAlgebra (ZMod p) (PGroupModel p lvl) :=
    fun e => ∏ i : Fin N₁, (groupRingVar p lvl i) ^ (e i).1
  have hM_mul : ∀ e₁ e₂, M e₁ * M e₂ =
      if ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i then
        M (TruncPoly.addExpDflt e₁ e₂)
      else 0 := by
    intro e₁ e₂
    dsimp only [M]
    rw [← Finset.prod_mul_distrib]
    have hpow : ∀ i, (groupRingVar p lvl i) ^ (e₁ i).1 * (groupRingVar p lvl i) ^ (e₂ i).1 =
        (groupRingVar p lvl i) ^ ((e₁ i).1 + (e₂ i).1) := fun i => (pow_add _ _ _).symm
    simp_rw [hpow]
    by_cases h : ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i
    · rw [ite_eq_left h]
      congr 1
      ext i
      simp [TruncPoly.addExpDflt, h i]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hsub : (e₁ i).1 + (e₂ i).1 = p ^ lvl i + ((e₁ i).1 + (e₂ i).1 - p ^ lvl i) := by omega
      rw [hsub, pow_add, groupRingVar_pow_eq_zero hp lvl i, zero_mul]
  { toFun := fun a => ∑ e : ∀ i : Fin N₁, Fin (p ^ lvl i), a.coeff e • M e
    map_one' := by
      rw [Finset.sum_eq_single (0 : ∀ i, Fin (p ^ lvl i))]
      · simp [M]
      · intro e _ he; simp [he]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    map_mul' := fun a b => by
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hM_mul]
      have hswap :
          (∑ e₂ : (∀ i, Fin (p ^ lvl i)), b.coeff e₂ •
            ∑ e₁ : (∀ i, Fin (p ^ lvl i)), a.coeff e₁ •
              (if ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i then
                M (TruncPoly.addExpDflt e₁ e₂)
              else 0)) =
          ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun q : (∀ i, Fin (p ^ lvl i)) × (∀ i, Fin (p ^ lvl i)) =>
                ∀ i, (q.1 i).1 + (q.2 i).1 < p ^ lvl i),
            (a.coeff q.1 * b.coeff q.2) • M (TruncPoly.addExpDflt q.1 q.2) := by
        calc
          ∑ e₂, b.coeff e₂ • ∑ e₁, a.coeff e₁ •
              (if ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i then M (TruncPoly.addExpDflt e₁ e₂) else 0)
            = ∑ e₂, ∑ e₁, (a.coeff e₁ * b.coeff e₂) •
                (if ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i then M (TruncPoly.addExpDflt e₁ e₂) else 0) := by
              refine Finset.sum_congr rfl fun e₂ _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun e₁ _ => ?_
              rw [smul_smul, mul_comm]
          _ = ∑ e₁, ∑ e₂, (a.coeff e₁ * b.coeff e₂) •
                (if ∀ i, (e₁ i).1 + (e₂ i).1 < p ^ lvl i then M (TruncPoly.addExpDflt e₁ e₂) else 0) :=
              Finset.sum_comm
          _ = ∑ q ∈ Finset.univ ×ˢ Finset.univ,
                (if ∀ i, (q.1 i).1 + (q.2 i).1 < p ^ lvl i then
                  (a.coeff q.1 * b.coeff q.2) • M (TruncPoly.addExpDflt q.1 q.2)
                else 0) := by
              rw [← Finset.sum_product']
              refine Finset.sum_congr rfl fun q _ => ?_
              split_ifs <;> simp
          _ = _ := Finset.sum_filter _ _ |>.symm
      rw [hswap]
      simp only [TruncPoly.mul_coeff, Finset.sum_smul]
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p : Σ _ : (∀ i, Fin (p ^ lvl i)), (∀ i, Fin (p ^ lvl i)) =>
          (p.2, TruncPoly.subExp p.1 p.2))
        (fun q : (∀ i, Fin (p ^ lvl i)) × (∀ i, Fin (p ^ lvl i)) =>
          ⟨TruncPoly.addExpDflt q.1 q.2, q.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨e, f⟩ hp_mem
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, TruncPoly.mem_leSet_iff] at hp_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        intro i
        simp only [TruncPoly.subExp]
        have hf := hp_mem i
        have he := (e i).2
        omega
      · rintro ⟨f, g⟩ hq_mem
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq_mem
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, TruncPoly.mem_leSet_iff]
        intro i
        simp only [TruncPoly.addExpDflt, hq_mem i, ↓reduceDIte]
        exact Nat.le_add_right _ _
      · rintro ⟨e, f⟩ hp_mem
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, TruncPoly.mem_leSet_iff] at hp_mem
        have hlt : ∀ i, (f i).1 + ((e i).1 - (f i).1) < p ^ lvl i := fun i => by
          have hf := hp_mem i
          have he := (e i).2
          omega
        refine Sigma.ext (funext fun i => ?_) (heq_of_eq rfl)
        ext
        simp only [TruncPoly.addExpDflt, TruncPoly.subExp, hlt i, ↓reduceDIte]
        exact Nat.add_sub_of_le (hp_mem i)
      · rintro ⟨f, g⟩ hq_mem
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq_mem
        ext i
        · rfl
        · simp only [TruncPoly.subExp, TruncPoly.addExpDflt, hq_mem i, ↓reduceDIte]
          exact Nat.add_sub_cancel_left _ _
      · rintro ⟨e, f⟩ hp_mem
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, TruncPoly.mem_leSet_iff] at hp_mem
        have hlt : ∀ i, (f i).1 + ((e i).1 - (f i).1) < p ^ lvl i := fun i => by
          have hf := hp_mem i
          have he := (e i).2
          omega
        have heq : TruncPoly.addExpDflt f (TruncPoly.subExp e f) = e := by
          ext i
          simp only [TruncPoly.addExpDflt, TruncPoly.subExp, hlt i, ↓reduceDIte]
          exact Nat.add_sub_of_le (hp_mem i)
        rw [heq]
    map_zero' := by simp
    map_add' := fun a b => by
      simp only [TruncPoly.add_coeff, add_smul, Finset.sum_add_distrib]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rw [Finset.sum_eq_single (0 : ∀ i, Fin (p ^ lvl i))]
      · simp [M]
      · intro e _ he; simp [he]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot }

/-- Ring isomorphism `𝔽_p[G] ≃+* TruncPoly p lvl` for `G = PGroupModel p lvl`. -/
def groupRingEquivTruncPoly {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    AddMonoidAlgebra (ZMod p) (PGroupModel p lvl) ≃+* TruncPoly p lvl :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let fromTVar : ∀ i : Fin N₁,
      fromTruncPoly hp lvl (TruncPoly.tVar (p := p) (lvl := lvl) i) = groupRingVar p lvl i ∨
        TruncPoly.tVar (p := p) (lvl := lvl) i = 0 := fun i => by
    by_cases h1i : 1 < p ^ lvl i
    · left
      change ∑ e, (TruncPoly.tVar (p := p) (lvl := lvl) i).coeff e •
          ∏ j, (groupRingVar p lvl j) ^ (e j).1 = groupRingVar p lvl i
      rw [Finset.sum_eq_single (fun j => if hji : j = i then ⟨1, hji ▸ h1i⟩ else 0)]
      · simp only [TruncPoly.tVar, h1i, ↓reduceDIte, TruncPoly.monom_coeff, ite_true, one_smul]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · intro e _ hne
        simp [TruncPoly.tVar, h1i, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · right
      simp [TruncPoly.tVar, h1i]
  { toFun := toTruncPoly hp lvl
    invFun := fromTruncPoly hp lvl
    left_inv := by
      intro f
      rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [toTruncPoly_single, map_smul, TruncPoly.evalTrunc, map_prod]
      let basisVec : Fin N₁ → PGroupModel p lvl := fun i => Pi.single i (1 : ZMod (p ^ lvl i))
      have hfac : ∀ i : Fin N₁,
          fromTruncPoly hp lvl (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) =
            AddMonoidAlgebra.single (basisVec i) (1 : ZMod p) := by
        intro i
        rw [map_add, map_one]
        rcases fromTVar i with ht | ht0
        · rw [ht, groupRingVar, add_sub_cancel]
        · rw [ht0, map_zero, add_zero]
          have h1i : ¬ 1 < p ^ lvl i := by
            intro h1
            have := TruncPoly.isDegAtLeast_tVar (p := p) (lvl := lvl) i
            have hcoeff := congrArg (fun a : TruncPoly p lvl =>
              a.coeff (fun j => if hji : j = i then ⟨1, hji ▸ h1⟩ else 0)) ht0
            simp only [TruncPoly.tVar, h1, ↓reduceDIte, TruncPoly.monom_coeff, ite_true,
              TruncPoly.zero_coeff] at hcoeff
            exact one_ne_zero hcoeff
          have hp1 : p ^ lvl i = 1 := by
            have := TruncPoly.pow_pos_lvl (p := p) (lvl := lvl) i; omega
          have hpi0 : basisVec i = 0 := by
            ext j
            by_cases hj : j = i
            · subst hj
              have h10 : (1 : ZMod (p ^ lvl j)) = 0 := by
                have hlt := ZMod.val_lt (1 : ZMod (p ^ lvl j))
                have h0 : (1 : ZMod (p ^ lvl j)).val = 0 := by omega
                rw [← ZMod.natCast_zmod_val (1 : ZMod (p ^ lvl j)), h0, Nat.cast_zero]
              simp [basisVec, h10]
            · simp [basisVec, hj]
          rw [hpi0, ← AddMonoidAlgebra.one_def]
      simp_rw [map_pow, hfac]
      have hpow_single : ∀ (i : Fin N₁) (k : ℕ),
          (AddMonoidAlgebra.single (basisVec i) (1 : ZMod p)) ^ k =
            AddMonoidAlgebra.single (k • basisVec i) (1 : ZMod p) := by
        intro i k
        induction k with
        | zero => simp [AddMonoidAlgebra.one_def]
        | succ k ih =>
            rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul', add_comm]
      simp_rw [hpow_single]
      have hprod_single : ∀ s : Finset (Fin N₁),
          (∏ i ∈ s, AddMonoidAlgebra.single ((x i).val • basisVec i) (1 : ZMod p)) =
          AddMonoidAlgebra.single (∑ i ∈ s, (x i).val • basisVec i) (1 : ZMod p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [AddMonoidAlgebra.one_def]
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
              Finset.sum_insert ha]
      rw [hprod_single]
      have hx_sum : ∑ i : Fin N₁, (x i).val • basisVec i = x := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [basisVec, nsmul_eq_mul]
        · intro i _ hij; simp [basisVec, hij]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hx_sum, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    right_inv := by
      intro a
      conv_rhs => rw [TruncPoly.eq_sum_monom a]
      conv_lhs => rw [TruncPoly.eq_sum_monom a]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, map_smul, ← TruncPoly.prod_tVar_pow e, map_prod, map_prod]
      have hvar : ∀ i : Fin N₁,
          toTruncPoly hp lvl (fromTruncPoly hp lvl (TruncPoly.tVar (p := p) (lvl := lvl) i)) =
            TruncPoly.tVar (p := p) (lvl := lvl) i := by
        intro i
        by_cases h1i : 1 < p ^ lvl i
        · have ht : fromTruncPoly hp lvl (TruncPoly.tVar (p := p) (lvl := lvl) i) =
              groupRingVar p lvl i :=
            (fromTVar i).resolve_right (by
              intro ht0
              have hcoeff := congrArg (fun a : TruncPoly p lvl =>
                a.coeff (fun j => if hji : j = i then ⟨1, hji ▸ h1i⟩ else 0)) ht0
              simp only [TruncPoly.tVar, h1i, ↓reduceDIte, TruncPoly.monom_coeff, ite_true,
                TruncPoly.zero_coeff] at hcoeff
              exact one_ne_zero hcoeff)
          rw [ht, groupRingVar, map_sub, map_one, toTruncPoly_single, one_smul]
          have heval : TruncPoly.evalTrunc
              (Pi.single i (1 : ZMod (p ^ lvl i)) : PGroupModel p lvl) =
              1 + TruncPoly.tVar (p := p) (lvl := lvl) i := by
            simp only [TruncPoly.evalTrunc]
            rw [Finset.prod_eq_single i]
            · have : Fact (1 < p ^ lvl i) := ⟨h1i⟩
              have hval1 : ((Pi.single i (1 : ZMod (p ^ lvl i)) : PGroupModel p lvl) i).val = 1 := by
                simp [ZMod.val_one]
              rw [hval1, pow_one]
            · intro j _ hj; simp [hj]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          rw [heval, add_sub_cancel_left]
        · have ht0 : TruncPoly.tVar (p := p) (lvl := lvl) i = 0 := by
            simp [TruncPoly.tVar, h1i]
          rw [ht0, map_zero, map_zero]
      simp_rw [map_pow, hvar]
    map_mul' := map_mul _
    map_add' := map_add _ }

end GroupRingEquiv

/-! ### Section 4: `sigmaG`, Proposition `prop:dp`, and additive basis corollaries -/

section PropositionDP

/-- The group-ring sum `Σ_G = ∑_{y ∈ G} g(y)` in `𝔽_p[G]`. -/
def sigmaG (G : Type*) [Fintype G] [AddCommGroup G] (p : ℕ) :
    AddMonoidAlgebra (ZMod p) G :=
  ∑ y : G, AddMonoidAlgebra.single y (1 : ZMod p)

lemma toTruncPoly_sigmaG {p N₁ : ℕ} (hp : p.Prime) (lvl : Fin N₁ → ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    toTruncPoly hp lvl (sigmaG (PGroupModel p lvl) p) = TruncPoly.topMonom := by
  intro _
  have : Fact p.Prime := ⟨hp⟩
  rw [sigmaG, map_sum]
  simp_rw [toTruncPoly_single, one_smul, TruncPoly.evalTrunc]
  rw [← Fintype.prod_sum
    (fun i (z : ZMod (p ^ lvl i)) => (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) ^ z.val)]
  rw [TruncPoly.topMonom_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsum_range :
      ∑ z : ZMod (p ^ lvl i), (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) ^ z.val =
        ∑ r ∈ Finset.range (p ^ lvl i), (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) ^ r := by
    refine Finset.sum_nbij' (fun z : ZMod (p ^ lvl i) => z.val)
      (fun r : ℕ => (r : ZMod (p ^ lvl i))) ?_ ?_ ?_ ?_ ?_
    · intro z _; exact Finset.mem_range.mpr (ZMod.val_lt z)
    · intro r _; exact Finset.mem_univ _
    · intro z _; exact ZMod.natCast_zmod_val z
    · intro r hr
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)
    · intro z _; rfl
  rw [hsum_range]
  have hpoly : (∑ r ∈ Finset.range (p ^ lvl i), (1 + Polynomial.X : Polynomial (ZMod p)) ^ r) =
      Polynomial.X ^ (p ^ lvl i - 1) := by
    have hX : (Polynomial.X : Polynomial (ZMod p)) ≠ 0 := Polynomial.X_ne_zero
    apply mul_left_cancel₀ hX
    have hgeom := mul_geom_sum (1 + Polynomial.X : Polynomial (ZMod p)) (p ^ lvl i)
    have hsub : (1 + Polynomial.X : Polynomial (ZMod p)) - 1 = Polynomial.X := by ring
    rw [hsub] at hgeom
    rw [hgeom, poly_one_add_X_pow_prime_pow hp (lvl i), add_sub_cancel_left]
    rw [← pow_succ', Nat.sub_add_cancel (TruncPoly.pow_pos_lvl (p := p) (lvl := lvl) i)]
  have heval := congrArg (Polynomial.aeval (TruncPoly.tVar (p := p) (lvl := lvl) i)) hpoly
  simpa [map_sum, map_pow, map_add, map_one] using heval

lemma prod_one_add_smul_var_sqZero {R : Type*} [CommRing R] {m : ℕ}
    (s : Finset (Fin m)) (f : Fin m → R) :
    (∏ a ∈ s, (1 + f a • (SqZeroAlg.var a : SqZeroAlg R m))) =
      ∑ T ∈ s.powerset, (∏ a ∈ T, f a) • (SqZeroAlg.monom T : SqZeroAlg R m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, add_mul, one_mul, Finset.mul_sum]
      have hterm :
          ∑ T ∈ s.powerset, (f a • (SqZeroAlg.var a : SqZeroAlg R m)) *
              ((∏ b ∈ T, f b) • (SqZeroAlg.monom T : SqZeroAlg R m)) =
            ∑ T ∈ s.powerset.image (insert a),
              (∏ b ∈ T, f b) • (SqZeroAlg.monom T : SqZeroAlg R m) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            SqZeroAlg.var, SqZeroAlg.monom_mul_monom,
            ite_eq_left (Finset.disjoint_singleton_left.mpr haT),
            Finset.singleton_union, Finset.prod_insert haT]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          ext x
          by_cases hx : x = a
          · subst hx; simp [ha₁, ha₂]
          · have hmem := congrArg (fun S : Finset (Fin m) => x ∈ S) heq
            simpa [Finset.mem_insert, hx] using hmem
      rw [hterm, Finset.powerset_insert, Finset.sum_union]
      rw [Finset.disjoint_left]
      intro T hTs hTimg
      rcases Finset.mem_image.mp hTimg with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hTs (Finset.mem_insert_self a T'))

lemma prod_one_add_sub_isDegAtLeast {p N₁ : ℕ} [NeZero p] {lvl : Fin N₁ → ℕ}
    (h l : Fin N₁ → TruncPoly p lvl)
    (hh : ∀ i, TruncPoly.IsDegAtLeast 1 (h i))
    (_hl : ∀ i, TruncPoly.IsDegAtLeast 1 (l i))
    (hhl : ∀ i, TruncPoly.IsDegAtLeast 2 (h i - l i))
    (s : Finset (Fin N₁)) :
    TruncPoly.IsDegAtLeast 1 (∏ i ∈ s, (1 + h i) - 1) ∧
      TruncPoly.IsDegAtLeast 2 ((∏ i ∈ s, (1 + h i) - 1) - ∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, sub_self, Finset.sum_empty]
      exact ⟨TruncPoly.IsDegAtLeast.zero 1, TruncPoly.IsDegAtLeast.zero 2⟩
  | insert i s hi ih =>
      rcases ih with ⟨ih1, ih2⟩
      set P := ∏ j ∈ s, (1 + h j) - 1
      set Q := ∑ j ∈ s, l j
      have hP : ∏ j ∈ s, (1 + h j) = 1 + P := by simp [P]
      rw [Finset.prod_insert hi, hP, Finset.sum_insert hi]
      have hid1 : (1 + h i) * (1 + P) - 1 = h i + P + h i * P := by ring
      have hid2 : (h i + P + h i * P) - (l i + Q) = (h i - l i) + (P - Q) + h i * P := by ring
      have hmul : TruncPoly.IsDegAtLeast 2 (h i * P) := (hh i).mul ih1
      refine ⟨?_, ?_⟩
      · rw [hid1]
        exact ((hh i).add ih1).add (hmul.mono (by omega))
      · rw [hid1, hid2]
        exact ((hhl i).add ih2).add hmul

lemma prod_replace_isDegAtLeast {p N₁ m : ℕ} [NeZero p] {lvl : Fin N₁ → ℕ}
    (f g : Fin m → TruncPoly p lvl)
    (hf : ∀ a, TruncPoly.IsDegAtLeast 1 (f a))
    (hg : ∀ a, TruncPoly.IsDegAtLeast 1 (g a))
    (hfg : ∀ a, TruncPoly.IsDegAtLeast 2 (f a - g a))
    (S : Finset (Fin m)) :
    TruncPoly.IsDegAtLeast S.card (∏ a ∈ S, f a) ∧
      TruncPoly.IsDegAtLeast (S.card + 1) (∏ a ∈ S, f a - ∏ a ∈ S, g a) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, Finset.prod_empty, sub_self]
      exact ⟨fun _ he => absurd he (Nat.not_lt_zero _), TruncPoly.IsDegAtLeast.zero 1⟩
  | insert a S ha ih =>
      rcases ih with ⟨ih1, ih2⟩
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
      have hid : f a * ∏ b ∈ S, f b - g a * ∏ b ∈ S, g b =
          (f a - g a) * ∏ b ∈ S, f b + g a * (∏ b ∈ S, f b - ∏ b ∈ S, g b) := by ring
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm S.card 1]
        exact (hf a).mul ih1
      · rw [hid]
        refine TruncPoly.IsDegAtLeast.add ?_ ?_
        · have hm := (hfg a).mul ih1
          rwa [Nat.add_comm 2 S.card] at hm
        · have hm := (hg a).mul ih2
          rwa [show 1 + (S.card + 1) = S.card + 1 + 1 by omega] at hm

lemma prod_one_add_var_eq_one_add_sum_sqZero {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin m) {ι : Type*} (s : Finset ι) (c : ι → R) :
    (∏ i ∈ s, (1 + c i • (SqZeroAlg.var a : SqZeroAlg R m))) =
      1 + (∑ i ∈ s, c i) • (SqZeroAlg.var a : SqZeroAlg R m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.sum_insert hi]
      have hmul : (c i • (SqZeroAlg.var a : SqZeroAlg R m)) *
          ((∑ j ∈ s, c j) • (SqZeroAlg.var a : SqZeroAlg R m)) = 0 := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, SqZeroAlg.var_mul_self,
          smul_zero, smul_zero]
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hmul, add_zero, add_assoc]
      rw [add_comm ((∑ j ∈ s, c j) • (SqZeroAlg.var a : SqZeroAlg R m)), ← add_smul]

/-- **Proposition 2.1 (`prop:dp`)**: In `𝔽_p[G]` for `G = PGroupModel p lvl`, if `J ⊆ Fin m` has
    cardinality `groupNilpDeg p lvl`, then
    `∏ a ∈ J, (g(v a) - 1) = ((∏ i, divPow (u i) (p ^ lvl i - 1)).coeff J) • Σ_G`,
    where `u i a = modPReduction hp hlvl (v a) i`. -/
theorem groupRing_prod_eq_coeff_smul_sigma {p N₁ m : ℕ} (hp : p.Prime)
    {lvl : Fin N₁ → ℕ} (hlvl : ∀ i, 1 ≤ lvl i)
    (v : Fin m → PGroupModel p lvl)
    (J : Finset (Fin m)) (hJ : J.card = groupNilpDeg p lvl) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let u : Fin N₁ → Fin m → ZMod p := fun i a => modPReduction hp hlvl (v a) i
    ∏ a ∈ J, (AddMonoidAlgebra.single (v a) (1 : ZMod p) - 1) =
      ((∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)).coeff J) • sigmaG (PGroupModel p lvl) p := by
  intro _ u
  apply (groupRingEquivTruncPoly hp lvl).injective
  change toTruncPoly hp lvl (∏ a ∈ J, (AddMonoidAlgebra.single (v a) (1 : ZMod p) - 1)) =
    toTruncPoly hp lvl
      (((∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)).coeff J) • sigmaG (PGroupModel p lvl) p)
  rw [map_smul, toTruncPoly_sigmaG hp lvl, map_prod]
  have hfac_eq : ∀ a : Fin m,
      toTruncPoly hp lvl (AddMonoidAlgebra.single (v a) (1 : ZMod p) - 1) =
        TruncPoly.evalTrunc (v a) - 1 := by
    intro a
    rw [map_sub, map_one, toTruncPoly_single, one_smul]
  simp_rw [hfac_eq]
  let L : Fin m → TruncPoly p lvl := fun a =>
    ∑ i : Fin N₁, u i a • TruncPoly.tVar (p := p) (lvl := lvl) i
  have hdeg_diff :
      ∏ a ∈ J, (TruncPoly.evalTrunc (v a) - 1) = ∏ a ∈ J, L a := by
    have hf1 : ∀ a, TruncPoly.IsDegAtLeast 1 (TruncPoly.evalTrunc (v a) - 1) ∧
        TruncPoly.IsDegAtLeast 2 ((TruncPoly.evalTrunc (v a) - 1) - L a) := by
      intro a
      let h : Fin N₁ → TruncPoly p lvl := fun i =>
        (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) ^ (v a i).val - 1
      let l : Fin N₁ → TruncPoly p lvl := fun i =>
        u i a • TruncPoly.tVar (p := p) (lvl := lvl) i
      have hl1 : ∀ i, TruncPoly.IsDegAtLeast 1 (l i) := fun i =>
        (TruncPoly.isDegAtLeast_tVar i).smul _
      have hhl2 : ∀ i, TruncPoly.IsDegAtLeast 2 (h i - l i) := fun i => by
        have hu : u i a = ((v a i).val : ZMod p) :=
          modPReduction_apply_eq_natCast_val hp hlvl (v a) i
        have hsub : h i - l i =
            (1 + TruncPoly.tVar (p := p) (lvl := lvl) i) ^ (v a i).val -
              (1 + ((v a i).val : ZMod p) • TruncPoly.tVar (p := p) (lvl := lvl) i) := by
          simp only [h, l, hu]
          ring
        rw [hsub]
        exact TruncPoly.one_add_tVar_pow_sub_isDegAtLeast_two i (v a i).val
      have hh1 : ∀ i, TruncPoly.IsDegAtLeast 1 (h i) := fun i => by
        have heq : h i = (h i - l i) + l i := by ring
        rw [heq]
        exact ((hhl2 i).mono (by omega)).add (hl1 i)
      have hprod := prod_one_add_sub_isDegAtLeast h l hh1 hl1 hhl2 Finset.univ
      have heval_eq : ∏ i : Fin N₁, (1 + h i) = TruncPoly.evalTrunc (v a) := by
        simp [TruncPoly.evalTrunc, h]
      rw [heval_eq] at hprod
      exact hprod
    have hL1 : ∀ a, TruncPoly.IsDegAtLeast 1 (L a) := fun a =>
      TruncPoly.IsDegAtLeast.sum Finset.univ _ fun i _ => (TruncPoly.isDegAtLeast_tVar i).smul _
    have hdiff := (prod_replace_isDegAtLeast
      (fun a => TruncPoly.evalTrunc (v a) - 1) L
      (fun a => (hf1 a).1) hL1 (fun a => (hf1 a).2) J).2
    rw [hJ] at hdiff
    exact sub_eq_zero.mp (hdiff.eq_zero_of_lt (Nat.lt_succ_self _))
  rw [hdeg_diff]
  let R := TruncPoly p lvl
  let ι : ZMod p →+* R := algebraMap (ZMod p) R
  let P : SqZeroAlg R m := ∏ a : Fin m, (1 + L a • (SqZeroAlg.var a : SqZeroAlg R m))
  have hP_lhs : P.coeff J = ∏ a ∈ J, L a := by
    have hP1 : P = ∑ T : Finset (Fin m), (∏ a ∈ T, L a) • (SqZeroAlg.monom T : SqZeroAlg R m) :=
      prod_one_add_smul_var_sqZero Finset.univ L
    rw [hP1, SqZeroAlg.sum_coeff, Finset.sum_eq_single J]
    · simp
    · intro T _ hT; simp [hT.symm]
    · intro hnot; exact absurd (Finset.mem_univ J) hnot
  have hP_mid : P = ∏ i : Fin N₁, ∏ a : Fin m,
      (1 + (u i a • TruncPoly.tVar (p := p) (lvl := lvl) i) •
        (SqZeroAlg.var a : SqZeroAlg R m)) := by
    dsimp only [P]
    have hL_prod : ∀ a : Fin m,
        (1 + L a • (SqZeroAlg.var a : SqZeroAlg R m)) =
          ∏ i : Fin N₁, (1 + (u i a • TruncPoly.tVar (p := p) (lvl := lvl) i) •
            (SqZeroAlg.var a : SqZeroAlg R m)) := fun a =>
      (prod_one_add_var_eq_one_add_sum_sqZero a Finset.univ
        (fun i => u i a • TruncPoly.tVar (p := p) (lvl := lvl) i)).symm
    simp_rw [hL_prod]
    exact Finset.prod_comm
  have hP_factor : ∀ i : Fin N₁,
      (∏ a : Fin m, (1 + (u i a • TruncPoly.tVar (p := p) (lvl := lvl) i) •
        (SqZeroAlg.var a : SqZeroAlg R m))) =
        ∑ r : Fin (p ^ lvl i), ((TruncPoly.tVar (p := p) (lvl := lvl) i) ^ r.1) •
          SqZeroAlg.map ι (divPow (u i) r.1) := by
    intro i
    rw [prod_one_add_smul_var_sqZero]
    refine SqZeroAlg.ext (funext fun S => ?_)
    rw [SqZeroAlg.sum_coeff, SqZeroAlg.sum_coeff]
    have hcoeff_lhs :
        (∑ T : Finset (Fin m),
          ((∏ a ∈ T, u i a • TruncPoly.tVar (p := p) (lvl := lvl) i) •
            (SqZeroAlg.monom T : SqZeroAlg R m)).coeff S) =
          ι (∏ a ∈ S, u i a) * (TruncPoly.tVar (p := p) (lvl := lvl) i) ^ S.card := by
      rw [Finset.sum_eq_single S]
      · simp only [SqZeroAlg.smul_coeff, SqZeroAlg.monom_coeff, ite_true, mul_one]
        induction S using Finset.induction_on with
        | empty => simp [ι]
        | insert a S' ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Finset.card_insert_of_notMem ha, ih, map_mul, pow_succ',
              Algebra.smul_def]
            ring
      · intro T _ hT; simp [hT.symm]
      · intro hnot; exact absurd (Finset.mem_univ S) hnot
    rw [Finset.powerset_univ, hcoeff_lhs]
    by_cases hS : S.card < p ^ lvl i
    · rw [Finset.sum_eq_single (⟨S.card, hS⟩ : Fin (p ^ lvl i))]
      · simp [mul_comm]
      · intro r _ hr
        have hne : S.card ≠ r.1 := fun h => hr (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hpow0 : (TruncPoly.tVar (p := p) (lvl := lvl) i) ^ S.card = 0 := by
        have hsub : S.card = p ^ lvl i + (S.card - p ^ lvl i) := by omega
        rw [hsub, pow_add, TruncPoly.tVar_pow_eq_zero, zero_mul]
      rw [hpow0, mul_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : S.card ≠ r.1 := by have := r.2; omega
      simp [hne]
  have hP_rhs : P.coeff J =
      ((∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)).coeff J) • TruncPoly.topMonom := by
    rw [hP_mid]
    simp_rw [hP_factor]
    rw [Fintype.prod_sum (fun i (r : Fin (p ^ lvl i)) =>
      ((TruncPoly.tVar (p := p) (lvl := lvl) i) ^ r.1) • SqZeroAlg.map ι (divPow (u i) r.1))]
    rw [SqZeroAlg.sum_coeff]
    have hterm : ∀ e : (∀ i : Fin N₁, Fin (p ^ lvl i)),
        (∏ i : Fin N₁, ((TruncPoly.tVar (p := p) (lvl := lvl) i) ^ (e i).1) •
          SqZeroAlg.map ι (divPow (u i) (e i).1)).coeff J =
          ((∏ i : Fin N₁, divPow (u i) (e i).1).coeff J) • TruncPoly.monom e := by
      intro e
      have hprod_smul : ∀ s : Finset (Fin N₁),
          (∏ i ∈ s, ((TruncPoly.tVar (p := p) (lvl := lvl) i) ^ (e i).1) •
            SqZeroAlg.map ι (divPow (u i) (e i).1)) =
            (∏ i ∈ s, (TruncPoly.tVar (p := p) (lvl := lvl) i) ^ (e i).1) •
              SqZeroAlg.map ι (∏ i ∈ s, divPow (u i) (e i).1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih,
              Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_mul]
      rw [hprod_smul Finset.univ, TruncPoly.prod_tVar_pow, SqZeroAlg.smul_coeff,
        SqZeroAlg.map_coeff, Algebra.smul_def, mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (TruncPoly.topExp : ∀ i : Fin N₁, Fin (p ^ lvl i))]
    · rfl
    · intro e _ he
      have hhom : (∏ i : Fin N₁, divPow (u i) (e i).1).IsHomog (TruncPoly.expDeg e) := by
        have hhom_s : ∀ s : Finset (Fin N₁),
            (∏ i ∈ s, divPow (u i) (e i).1).IsHomog (∑ i ∈ s, (e i).1) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using SqZeroAlg.IsHomog.one
          | insert i s hi ih =>
              rw [Finset.prod_insert hi, Finset.sum_insert hi]
              exact (divPow_isHomog _ _).mul ih
        exact hhom_s Finset.univ
      have hdeg_ne : J.card ≠ TruncPoly.expDeg e := by
        rw [hJ]
        intro heq
        exact he ((TruncPoly.expDeg_eq_groupNilpDeg_iff e).mp heq.symm)
      rw [hhom J hdeg_ne, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [← hP_lhs, hP_rhs]

lemma addMonoidAlgebra_coeff_sum_apply {R G ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R G) (z : G) :
    (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- If `∏ a ∈ J, (g(v a) - 1) = c • Σ_G` with `c ≠ 0` in `𝔽_p[G]`, then `J` is an additive
    basis of `G`. -/
theorem additive_basis_of_groupRing_prod {G : Type*} [Fintype G] [AddCommGroup G]
    {p m : ℕ} {v : Fin m → G} {J : Finset (Fin m)} {c : ZMod p} (hc : c ≠ 0)
    (hprod : ∏ a ∈ J, (AddMonoidAlgebra.single (v a) (1 : ZMod p) - 1) = c • sigmaG G p) :
    ∀ y : G, ∃ I ⊆ J, ∑ a ∈ I, v a = y := by
  have hexpand : ∀ S : Finset (Fin m),
      ∏ a ∈ S, (AddMonoidAlgebra.single (v a) (1 : ZMod p) - 1) =
        ∑ I ∈ S.powerset, (-1 : ZMod p) ^ (S.card - I.card) •
          AddMonoidAlgebra.single (∑ a ∈ I, v a) (1 : ZMod p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum]
        have hterm :
            ∑ I ∈ S.powerset, AddMonoidAlgebra.single (v a) (1 : ZMod p) *
                ((-1 : ZMod p) ^ (S.card - I.card) •
                  AddMonoidAlgebra.single (∑ b ∈ I, v b) (1 : ZMod p)) =
              ∑ I ∈ S.powerset.image (insert a),
                (-1 : ZMod p) ^ ((insert a S).card - I.card) •
                  AddMonoidAlgebra.single (∑ b ∈ I, v b) (1 : ZMod p) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun I hI => ?_
            have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
            rw [Algebra.mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
              Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haI,
              Nat.succ_sub_succ_eq_sub, Finset.sum_insert haI]
          · intro I₁ hI₁ I₂ hI₂ heq
            have ha₁ : a ∉ I₁ := fun h => ha (Finset.mem_powerset.mp hI₁ h)
            have ha₂ : a ∉ I₂ := fun h => ha (Finset.mem_powerset.mp hI₂ h)
            ext x
            by_cases hx : x = a
            · subst hx; simp [ha₁, ha₂]
            · have hmem := congrArg (fun T : Finset (Fin m) => x ∈ T) heq
              simpa [Finset.mem_insert, hx] using hmem
        rw [hterm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        have hneg2 :
            ∑ I ∈ S.powerset, -((-1 : ZMod p) ^ (S.card - I.card) •
                AddMonoidAlgebra.single (∑ b ∈ I, v b) (1 : ZMod p)) =
              ∑ I ∈ S.powerset, (-1 : ZMod p) ^ ((insert a S).card - I.card) •
                AddMonoidAlgebra.single (∑ b ∈ I, v b) (1 : ZMod p) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          have hle : I.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hI)
          rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ', neg_one_mul,
            neg_smul]
        rw [hneg2, Finset.powerset_insert, add_comm, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro I hIS hIimg
        rcases Finset.mem_image.mp hIimg with ⟨I', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hIS (Finset.mem_insert_self a I'))
  intro y
  have hy := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff y) hprod
  rw [hexpand J] at hy
  have hrhs : (c • sigmaG G p).coeff y = c := by
    rw [sigmaG, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      addMonoidAlgebra_coeff_sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro z _ hzy
      simp [AddMonoidAlgebra.coeff_single, hzy]
    · intro hnot; exact absurd (Finset.mem_univ y) hnot
  rw [hrhs] at hy
  by_contra hnone
  push Not at hnone
  have hlhs : (∑ I ∈ J.powerset, (-1 : ZMod p) ^ (J.card - I.card) •
      AddMonoidAlgebra.single (∑ a ∈ I, v a) (1 : ZMod p)).coeff y = 0 := by
    rw [addMonoidAlgebra_coeff_sum_apply]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hne : ∑ a ∈ I, v a ≠ y := hnone I (Finset.mem_powerset.mp hI)
    simp [AddMonoidAlgebra.coeff_single, hne]
  rw [hlhs] at hy
  exact hc hy.symm

/-- **Perturbation & rescaling invariance corollary of `prop:dp`**:
    If `∏ i, divPow (u i) (p ^ lvl i - 1) ≠ 0`, then there exists `J` of cardinality
    `groupNilpDeg p lvl` that remains a group-ring certificate and an additive basis under
    arbitrary `pG`-perturbations `v a ↦ v a + p w a` and unit rescalings `v a ↦ λ a • v a`. -/
theorem additive_basis_of_divPow_prod_ne_zero {p N₁ m : ℕ} (hp : p.Prime)
    {lvl : Fin N₁ → ℕ} (hlvl : ∀ i, 1 ≤ lvl i)
    (v : Fin m → PGroupModel p lvl)
    (hne : (∏ i : Fin N₁,
      divPow (fun a => modPReduction hp hlvl (v a) i) (p ^ lvl i - 1)) ≠ 0) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ∃ J : Finset (Fin m), J.card = groupNilpDeg p lvl ∧
      ∀ (w : Fin m → PGroupModel p lvl) (lam : Fin m → ℤ),
        (∀ a ∈ J, ¬ ((p : ℤ) ∣ lam a)) →
        (∃ c : ZMod p, c ≠ 0 ∧
          ∏ a ∈ J, (AddMonoidAlgebra.single (lam a • v a + (p : ℤ) • w a) (1 : ZMod p) - 1) =
            c • sigmaG (PGroupModel p lvl) p) ∧
        (∀ y : PGroupModel p lvl, ∃ I ⊆ J, ∑ a ∈ I, (lam a • v a + (p : ℤ) • w a) = y) := by
  intro _
  have : Fact p.Prime := ⟨hp⟩
  let u : Fin N₁ → Fin m → ZMod p := fun i a => modPReduction hp hlvl (v a) i
  have hne' : (∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)) ≠ 0 := hne
  have hex : ∃ J : Finset (Fin m),
      (∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)).coeff J ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne'
    ext J
    exact hall J
  obtain ⟨J, hJnz⟩ := hex
  have hhom : (∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)).IsHomog (groupNilpDeg p lvl) := by
    have hhom_s : ∀ s : Finset (Fin N₁),
        (∏ i ∈ s, divPow (u i) (p ^ lvl i - 1)).IsHomog (∑ i ∈ s, (p ^ lvl i - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using SqZeroAlg.IsHomog.one
      | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          exact (divPow_isHomog _ _).mul ih
    exact hhom_s Finset.univ
  have hJcard : J.card = groupNilpDeg p lvl := by
    by_contra hne_card
    exact hJnz (hhom J hne_card)
  refine ⟨J, hJcard, fun w lam hlam => ?_⟩
  let v' : Fin m → PGroupModel p lvl := fun a => lam a • v a + (p : ℤ) • w a
  let u' : Fin N₁ → Fin m → ZMod p := fun i a => modPReduction hp hlvl (v' a) i
  have hu' : ∀ i a, u' i a = (lam a : ZMod p) * u i a := by
    intro i a
    have hpz : ((p : ℤ) : ZMod p) = 0 := by norm_cast; exact ZMod.natCast_self p
    have hmod := congrFun
      (calc modPReduction hp hlvl (v' a)
          = modPReduction hp hlvl (lam a • v a) + modPReduction hp hlvl ((p : ℤ) • w a) :=
            map_add _ _ _
        _ = (lam a : ZMod p) • modPReduction hp hlvl (v a) +
              ((p : ℤ) : ZMod p) • modPReduction hp hlvl (w a) := by
            rw [modPReduction_zsmul, modPReduction_zsmul]
        _ = (lam a : ZMod p) • modPReduction hp hlvl (v a) := by
            rw [hpz, zero_smul, add_zero]) i
    simpa [u', u, Pi.smul_apply, smul_eq_mul] using hmod
  let c_lam : Fin m → ZMod p := fun a => (lam a : ZMod p)
  have hscale : (∏ i : Fin N₁, divPow (u' i) (p ^ lvl i - 1)) =
      SqZeroAlg.scaleAlg c_lam (∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [scaleAlg_divPow]
    congr 1
    ext a
    exact hu' i a
  let c : ZMod p := (∏ i : Fin N₁, divPow (u' i) (p ^ lvl i - 1)).coeff J
  have hc_eq : c = (∏ a ∈ J, c_lam a) * (∏ i : Fin N₁, divPow (u i) (p ^ lvl i - 1)).coeff J := by
    simp only [c, hscale, SqZeroAlg.scaleAlg_coeff]
  have hprod_nz : (∏ a ∈ J, c_lam a) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a ha h0
    exact hlam a ha ((ZMod.intCast_zmod_eq_zero_iff_dvd (lam a) p).mp h0)
  have hc_nz : c ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero hprod_nz hJnz
  have hprod_gr : ∏ a ∈ J, (AddMonoidAlgebra.single (v' a) (1 : ZMod p) - 1) =
      c • sigmaG (PGroupModel p lvl) p :=
    groupRing_prod_eq_coeff_smul_sigma hp hlvl v' J hJcard
  refine ⟨⟨c, hc_nz, hprod_gr⟩, additive_basis_of_groupRing_prod hc_nz hprod_gr⟩

end PropositionDP

end AdditiveBases.PrimePower
