/-
  AdditiveBases/Nullstellensatz.lean
  Section 2 (from products to subset sums, Boolean cube alternating sum, Theorem 1 reduction
  assuming Theorem 2, plus the `p = 2` case and support condition for `2p - 2` bases minus
  at most `p - 1` deletions) and Section 8 (arbitrary coefficient lists, Corollary 8 reduction
  assuming Theorem 2, univariate and multivariate Lagrange functional extraction, substitution
  factorial identity, and combinatorial criteria for `k` bases with lists of size `b + 1`).
-/
import AdditiveBases.SqZeroAlg
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

/-! ### Part 1: Products of `(p - 1)`-th powers and column rescaling in `SqZeroAlg` -/

section ProdPow

/-- The product `∏ i, (linForm (u i)) ^ (p - 1)` in `SqZeroAlg R m`. -/
def prodPow (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ} (u : Fin n → Fin m → R) :
    SqZeroAlg R m :=
  ∏ i : Fin n, (SqZeroAlg.linForm (u i)) ^ (p - 1)

lemma SqZeroAlg.IsHomog.prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (f : ι → SqZeroAlg R m)
    (hf : ∀ i ∈ s, SqZeroAlg.IsHomog (e i) (f i)) :
    SqZeroAlg.IsHomog (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact SqZeroAlg.IsHomog.one
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `prodPow p u` is homogeneous of degree `n * (p - 1)`. -/
lemma prodPow_isHomog (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ} (u : Fin n → Fin m → R) :
    (prodPow p u).IsHomog (n * (p - 1)) := by
  have h := SqZeroAlg.IsHomog.prod Finset.univ (fun _ : Fin n => (p - 1) * 1)
    (fun i : Fin n => (SqZeroAlg.linForm (u i)) ^ (p - 1))
    (fun i _ => (SqZeroAlg.IsHomog.linForm (u i)).pow (p - 1))
  simpa [prodPow] using h

/-- Coordinate-rescaling endomorphism of `SqZeroAlg R m`, scaling `x_j ↦ c_j x_j`. -/
def SqZeroAlg.scaleAlg {R : Type*} [CommRing R] {m : ℕ} (c : Fin m → R) :
    SqZeroAlg R m →+* SqZeroAlg R m where
  toFun a := ⟨fun S => (∏ j ∈ S, c j) * a.coeff S⟩
  map_one' := by
    ext S
    simp only [SqZeroAlg.one_coeff]
    by_cases h : S = ∅
    · subst h; simp
    · simp [h]
  map_mul' a b := by
    ext S
    simp only [SqZeroAlg.mul_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hsub : I ⊆ S := Finset.mem_powerset.mp hI
    have hprod : (∏ j ∈ I, c j) * (∏ j ∈ S \ I, c j) = ∏ j ∈ S, c j := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    calc
      (∏ j ∈ S, c j) * (a.coeff I * b.coeff (S \ I))
          = ((∏ j ∈ I, c j) * (∏ j ∈ S \ I, c j)) * (a.coeff I * b.coeff (S \ I)) := by
            rw [hprod]
      _ = (∏ j ∈ I, c j) * a.coeff I * ((∏ j ∈ S \ I, c j) * b.coeff (S \ I)) := by ring
  map_zero' := by ext S; simp
  map_add' a b := by ext S; simp [mul_add]

@[simp] lemma SqZeroAlg.scaleAlg_coeff {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (a : SqZeroAlg R m) (S : Finset (Fin m)) :
    (SqZeroAlg.scaleAlg c a).coeff S = (∏ j ∈ S, c j) * a.coeff S := rfl

lemma SqZeroAlg.scaleAlg_linForm {R : Type*} [CommRing R] {m : ℕ}
    (c v : Fin m → R) :
    SqZeroAlg.scaleAlg c (SqZeroAlg.linForm v) = SqZeroAlg.linForm (fun j => c j * v j) := by
  ext S
  by_cases hS : S.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
    simp
  · rw [SqZeroAlg.scaleAlg_coeff, SqZeroAlg.linForm_coeff_of_card_ne_one v hS,
        SqZeroAlg.linForm_coeff_of_card_ne_one _ hS, mul_zero]

/-- Rescaling column `j` by `c j` multiplies the `J`-coefficient of `prodPow` by `∏ j ∈ J, c j`. -/
lemma prodPow_scale_coeff (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (c : Fin m → R) (J : Finset (Fin m)) :
    (prodPow p (fun i j => c j * u i j)).coeff J =
      (∏ j ∈ J, c j) * (prodPow p u).coeff J := by
  have h : SqZeroAlg.scaleAlg c (prodPow p u) = prodPow p (fun i j => c j * u i j) := by
    simp only [prodPow, map_prod, map_pow, SqZeroAlg.scaleAlg_linForm]
  rw [← h, SqZeroAlg.scaleAlg_coeff]

end ProdPow

/-! ### Part 2: Homogeneous product and target polynomial `F_y` -/

section TargetPoly

/-- The ordinary homogeneous product `∏ i, (∑ j, u i j * X j)^q` in `MvPolynomial (Fin m) R`. -/
def homogProdPoly (q : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) : MvPolynomial (Fin m) R :=
  ∏ i : Fin n, (∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ q

/-- The target polynomial `F_y(x) = ∏ i, (1 - (∑ j, u i j * x_j - y_i)^q)`. -/
def targetPoly (q : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) : MvPolynomial (Fin m) R :=
  ∏ i : Fin n,
    (1 - (∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j - MvPolynomial.C (y i)) ^ q)

lemma toSqZero_homogProdPoly (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) :
    SqZeroAlg.toSqZero (homogProdPoly (p - 1) u) = prodPow p u := by
  simp only [homogProdPoly, prodPow, map_prod, map_pow, SqZeroAlg.toSqZero_linForm]

lemma homogProdPoly_coeff_sqfree (p : ℕ) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (J : Finset (Fin m)) :
    (homogProdPoly (p - 1) u).coeff (SqZeroAlg.sqfreeDeg J) = (prodPow p u).coeff J := by
  rw [← SqZeroAlg.toSqZero_coeff_squarefree, toSqZero_homogProdPoly]

private lemma coeff_eq_zero_of_totalDegree_lt {R : Type*} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin m) R} {d : Fin m →₀ ℕ}
    (h : f.totalDegree < d.sum fun _ k => k) : f.coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : d.sum (fun _ k => k) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) hmem
  omega

private lemma totalDegree_sub_le {R : Type*} [CommRing R] {m : ℕ}
    (a b : MvPolynomial (Fin m) R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add a (-b)).trans ?_
  have hneg : (-b).totalDegree ≤ b.totalDegree := by
    apply MvPolynomial.totalDegree_le_of_support_subset
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    simpa using hd
  exact max_le_max_left _ hneg

private lemma totalDegree_C_mul_X_le {R : Type*} [CommRing R] {m : ℕ}
    (r : R) (j : Fin m) :
    (MvPolynomial.C r * MvPolynomial.X j : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hX : (MvPolynomial.X j : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simp
  exact hX

private lemma totalDegree_linFormPoly_le {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) :
    (∑ j : Fin m, MvPolynomial.C (v j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro j _
  exact totalDegree_C_mul_X_le (v j) j

private lemma prod_add_lower_degree {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    {q : ℕ} (hq : 1 ≤ q) (s : Finset ι)
    (H E : ι → MvPolynomial (Fin m) R)
    (hH : ∀ i ∈ s, (H i).totalDegree ≤ q)
    (hE : ∀ i ∈ s, (E i).totalDegree ≤ q - 1) :
    (∏ i ∈ s, (H i + E i)).totalDegree ≤ s.card * q ∧
    (∏ i ∈ s, H i).totalDegree ≤ s.card * q ∧
    ∀ d : Fin m →₀ ℕ, s.card * q ≤ (d.sum fun _ k => k) →
      (∏ i ∈ s, (H i + E i)).coeff d = (∏ i ∈ s, H i).coeff d := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_, ?_⟩
      · simp [MvPolynomial.totalDegree_one]
      · simp [MvPolynomial.totalDegree_one]
      · intro d _; simp
  | insert a s ha ih =>
      have hH' : ∀ i ∈ s, (H i).totalDegree ≤ q :=
        fun i hi => hH i (Finset.mem_insert_of_mem hi)
      have hE' : ∀ i ∈ s, (E i).totalDegree ≤ q - 1 :=
        fun i hi => hE i (Finset.mem_insert_of_mem hi)
      obtain ⟨hdegP, hdegQ, hcoeff⟩ := ih hH' hE'
      have hHa : (H a).totalDegree ≤ q := hH a (Finset.mem_insert_self a s)
      have hEa : (E a).totalDegree ≤ q - 1 := hE a (Finset.mem_insert_self a s)
      have hHEa : (H a + E a).totalDegree ≤ q := by
        refine (MvPolynomial.totalDegree_add _ _).trans ?_
        exact max_le hHa (by omega)
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul,
          Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · intro d hd
        set P := ∏ i ∈ s, (H i + E i)
        set Q := ∏ i ∈ s, H i
        rw [add_mul]
        have hEP_deg : (E a * P).totalDegree < d.sum fun _ k => k := by
          have h1 := MvPolynomial.totalDegree_mul (E a) P
          omega
        have hEP0 : (E a * P).coeff d = 0 := coeff_eq_zero_of_totalDegree_lt hEP_deg
        have hadd : (H a * P + E a * P).coeff d = (H a * P).coeff d + (E a * P).coeff d :=
          congrArg (fun f => f d) (AddMonoidAlgebra.coeff_add (H a * P) (E a * P))
        rw [hadd, hEP0, add_zero]
        have hdiff0 : (H a * (P - Q)).coeff d = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxadd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
          have hsum : (x.1.sum fun _ k => k) + (x.2.sum fun _ k => k) = d.sum fun _ k => k := by
            rw [← hxadd]
            exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
          by_cases h1 : (H a).coeff x.1 = 0
          · rw [h1, zero_mul]
          · have hmem1 : x.1 ∈ (H a).support := MvPolynomial.mem_support_iff.mpr h1
            have hle1 : (x.1.sum fun _ k => k) ≤ (H a).totalDegree :=
              Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ k => k) hmem1
            have hge2 : s.card * q ≤ x.2.sum fun _ k => k := by omega
            have hPQ : (P - Q).coeff x.2 = 0 := by
              rw [MvPolynomial.coeff_sub, hcoeff x.2 hge2, sub_self]
            rw [hPQ, mul_zero]
        have hsub : (H a * P).coeff d - (H a * Q).coeff d = 0 := by
          rw [← MvPolynomial.coeff_sub, ← mul_sub, hdiff0]
        exact sub_eq_zero.mp hsub

private lemma factor_decomp {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) (r : R) :
    let L : MvPolynomial (Fin m) R := ∑ j : Fin m, MvPolynomial.C (v j) * MvPolynomial.X j
    ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L - MvPolynomial.C r) ^ q) = (-(L ^ q)) + E := by
  intro L
  let E : MvPolynomial (Fin m) R :=
    1 - ∑ k ∈ Finset.range q,
      L ^ k * (MvPolynomial.C (-r)) ^ (q - k) * ((q.choose k : ℕ) : MvPolynomial (Fin m) R)
  refine ⟨E, ?_, ?_⟩
  · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_one]; omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro k hk
      have hklt : k < q := Finset.mem_range.mp hk
      have h1 : (L ^ k).totalDegree ≤ k := by
        refine (MvPolynomial.totalDegree_pow L k).trans ?_
        have hL := totalDegree_linFormPoly_le v
        calc k * L.totalDegree ≤ k * 1 := Nat.mul_le_mul_left k hL
          _ = k := mul_one k
      have h2 : ((MvPolynomial.C (-r) : MvPolynomial (Fin m) R) ^ (q - k)).totalDegree = 0 := by
        rw [← map_pow, MvPolynomial.totalDegree_C]
      have h3 : (((q.choose k : ℕ) : MvPolynomial (Fin m) R)).totalDegree = 0 := by
        have : (((q.choose k : ℕ) : MvPolynomial (Fin m) R)) = MvPolynomial.C (q.choose k : R) := by
          simp
        rw [this, MvPolynomial.totalDegree_C]
      have hm1 := MvPolynomial.totalDegree_mul (L ^ k * (MvPolynomial.C (-r)) ^ (q - k))
        ((q.choose k : ℕ) : MvPolynomial (Fin m) R)
      have hm2 := MvPolynomial.totalDegree_mul (L ^ k) ((MvPolynomial.C (-r)) ^ (q - k))
      omega
  · have hpow : (L - MvPolynomial.C r) ^ q =
        (∑ k ∈ Finset.range q,
          L ^ k * (MvPolynomial.C (-r)) ^ (q - k) * ((q.choose k : ℕ) : MvPolynomial (Fin m) R)) +
          L ^ q := by
      have hsub : L - MvPolynomial.C r = L + MvPolynomial.C (-r) := by
        rw [map_neg, sub_eq_add_neg]
      rw [hsub, add_pow, Finset.sum_range_succ]
      simp
    rw [hpow]
    dsimp only [E]
    ring

/-- The total degree of `targetPoly q u y` is at most `n * q` when `1 ≤ q`. -/
lemma targetPoly_totalDegree_le {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) :
    (targetPoly q u y).totalDegree ≤ n * q := by
  let L : Fin n → MvPolynomial (Fin m) R :=
    fun i => ∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j
  have hex : ∀ i : Fin n, ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L i - MvPolynomial.C (y i)) ^ q) = (-(L i ^ q)) + E :=
    fun i => factor_decomp hq (u i) (y i)
  choose E hEdeg hEeq using hex
  have hHdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (-(L i ^ q)).totalDegree ≤ q := by
    intro i _
    have hneg : (-(L i ^ q)).totalDegree ≤ (L i ^ q).totalDegree := by
      apply MvPolynomial.totalDegree_le_of_support_subset
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      simpa using hd
    refine hneg.trans ((MvPolynomial.totalDegree_pow (L i) q).trans ?_)
    have hL := totalDegree_linFormPoly_le (u i)
    calc q * (L i).totalDegree ≤ q * 1 := Nat.mul_le_mul_left q hL
      _ = q := mul_one q
  have hmain := prod_add_lower_degree hq (Finset.univ : Finset (Fin n))
    (fun i => -(L i ^ q)) E hHdeg (fun i _ => hEdeg i)
  have hprod_eq : targetPoly q u y = ∏ i : Fin n, (-(L i ^ q) + E i) := by
    unfold targetPoly
    refine Finset.prod_congr rfl fun i _ => hEeq i
  rw [hprod_eq]
  simpa using hmain.1

/-- For any exponent vector `d` of total degree at least `n * q`, the `d`-coefficient of
    `targetPoly q u y` equals `(-1)^n` times the `d`-coefficient of `homogProdPoly q u`. -/
lemma targetPoly_coeff_top {q : ℕ} (hq : 1 ≤ q) {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → Fin m → R) (y : Fin n → R) {d : Fin m →₀ ℕ}
    (hd : n * q ≤ d.sum fun _ k => k) :
    (targetPoly q u y).coeff d = (-1 : R) ^ n * (homogProdPoly q u).coeff d := by
  let L : Fin n → MvPolynomial (Fin m) R :=
    fun i => ∑ j : Fin m, MvPolynomial.C (u i j) * MvPolynomial.X j
  have hex : ∀ i : Fin n, ∃ E : MvPolynomial (Fin m) R,
      E.totalDegree ≤ q - 1 ∧
      (1 - (L i - MvPolynomial.C (y i)) ^ q) = (-(L i ^ q)) + E :=
    fun i => factor_decomp hq (u i) (y i)
  choose E hEdeg hEeq using hex
  have hHdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (-(L i ^ q)).totalDegree ≤ q := by
    intro i _
    have hneg : (-(L i ^ q)).totalDegree ≤ (L i ^ q).totalDegree := by
      apply MvPolynomial.totalDegree_le_of_support_subset
      intro e he
      rw [MvPolynomial.mem_support_iff] at he ⊢
      simpa using he
    refine hneg.trans ((MvPolynomial.totalDegree_pow (L i) q).trans ?_)
    have hL := totalDegree_linFormPoly_le (u i)
    calc q * (L i).totalDegree ≤ q * 1 := Nat.mul_le_mul_left q hL
      _ = q := mul_one q
  have hmain := prod_add_lower_degree hq (Finset.univ : Finset (Fin n))
    (fun i => -(L i ^ q)) E hHdeg (fun i _ => hEdeg i)
  have hprod_eq : targetPoly q u y = ∏ i : Fin n, (-(L i ^ q) + E i) := by
    unfold targetPoly
    refine Finset.prod_congr rfl fun i _ => hEeq i
  have hcard : (Finset.univ : Finset (Fin n)).card * q ≤ d.sum fun _ k => k := by
    simpa using hd
  rw [hprod_eq, hmain.2.2 d hcard]
  have hneg_prod : (∏ i : Fin n, -(L i ^ q)) =
      MvPolynomial.C ((-1 : R) ^ n) * homogProdPoly q u := by
    have h1 : (∏ i : Fin n, -(L i ^ q)) =
        ∏ i : Fin n, ((-1 : MvPolynomial (Fin m) R) * L i ^ q) := by
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hC : ((-1 : MvPolynomial (Fin m) R) ^ n) = MvPolynomial.C ((-1 : R) ^ n) := by
      simp
    rw [hC]
    rfl
  rw [hneg_prod, MvPolynomial.coeff_C_mul]

/-- Fermat's Little Theorem bridge: if `eval x (targetPoly (p - 1) (fun i j => v j i) y) ≠ 0`
    over `ZMod p`, then `∑ j, x j • v j = y`. -/
lemma eval_targetPoly_ne_zero_imp_eq {p n m : ℕ} [Fact p.Prime]
    (v : Fin m → (Fin n → ZMod p)) (y : Fin n → ZMod p) (x : Fin m → ZMod p)
    (heval : MvPolynomial.eval x (targetPoly (p - 1) (fun i j => v j i) y) ≠ 0) :
    ∑ j : Fin m, x j • v j = y := by
  ext i
  have hi : MvPolynomial.eval x
      (1 - (∑ j : Fin m, MvPolynomial.C (v j i) * MvPolynomial.X j - MvPolynomial.C (y i)) ^
        (p - 1)) ≠ 0 := by
    intro h0
    apply heval
    unfold targetPoly
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  simp only [map_sub, map_one, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X] at hi
  set z : ZMod p := (∑ j : Fin m, v j i * x j) - y i
  have hz : z = 0 := by
    by_contra hzne
    have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hzne
    exact hi (by rw [hflt, sub_self])
  have heq : ∑ j : Fin m, v j i * x j = y i := sub_eq_zero.mp hz
  rw [← heq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm (x j) (v j i)

end TargetPoly

/-! ### Part 3: Section 2 — Boolean cube alternating sum & Theorem 1 reduction -/

section Section2

private lemma alternating_powerset_sum {R : Type*} [CommRing R] {α : Type*} (A : Finset α) :
    ∑ K ∈ A.powerset, (-1 : R) ^ (A.card - K.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
      rw [ite_eq_right (Finset.insert_ne_empty a s)]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun K hK => ?_
          have hKsub : K ⊆ s := Finset.mem_powerset.mp hK
          have haK : a ∉ K := fun h => ha (hKsub h)
          have hKle : K.card ≤ s.card := Finset.card_le_card hKsub
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haK]
          have h1 : s.card + 1 - K.card = (s.card - K.card) + 1 := by omega
          have h2 : s.card + 1 - (K.card + 1) = s.card - K.card := by omega
          rw [h1, h2, pow_succ]
          ring
        · intro K₁ hK₁ K₂ hK₂ heq
          have ha₁ : a ∉ K₁ := fun h => ha (Finset.mem_powerset.mp hK₁ h)
          have ha₂ : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha₁, ha₂]
          · have hmem := Finset.ext_iff.mp heq x
            simpa [Finset.mem_insert, hxa] using hmem
      · rw [Finset.disjoint_left]
        intro K hK1 hK2
        rcases Finset.mem_image.mp hK2 with ⟨K', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a K'))

private lemma prod_indicator_pow {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m →₀ ℕ) (I : Finset (Fin m)) :
    (∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
      if e.support ⊆ I then 1 else 0 := by
  by_cases hsub : e.support ⊆ I
  · rw [ite_eq_left hsub]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [ite_eq_left (hsub hj), one_pow]
  · rw [ite_eq_right hsub]
    rw [Finset.not_subset] at hsub
    obtain ⟨j, hj_supp, hjI⟩ := hsub
    refine Finset.prod_eq_zero hj_supp ?_
    rw [ite_eq_right hjI]
    exact zero_pow (Finsupp.mem_support_iff.mp hj_supp)

private lemma boolean_cube_monomial_sum {R : Type*} [CommRing R] {m : ℕ}
    (J : Finset (Fin m)) (e : Fin m →₀ ℕ) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) *
        (∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
      if e.support = J then 1 else 0 := by
  simp_rw [prod_indicator_pow]
  by_cases hsub : e.support ⊆ J
  · have hsum :
        ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) * (if e.support ⊆ I then (1 : R) else 0) =
        ∑ K ∈ (J \ e.support).powerset, (-1 : R) ^ ((J \ e.support).card - K.card) := by
      have h1 :
          ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) * (if e.support ⊆ I then (1 : R) else 0) =
          ∑ I ∈ J.powerset.filter (fun I => e.support ⊆ I), (-1 : R) ^ (J.card - I.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        split_ifs <;> simp
      rw [h1]
      refine Finset.sum_nbij' (fun I => I \ e.support) (fun K => e.support ∪ K)
        ?_ ?_ ?_ ?_ ?_
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIJ, _⟩
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hIJ) (Finset.Subset.refl _))
      · intro K hK
        have hKsub : K ⊆ J \ e.support := Finset.mem_powerset.mp hK
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
        exact Finset.union_subset hsub (hKsub.trans Finset.sdiff_subset)
      · intro I hI
        exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2
      · intro K hK
        have hdisj : Disjoint e.support K :=
          Disjoint.mono_right (Finset.mem_powerset.mp hK) disjoint_sdiff_self_right
        exact Finset.union_sdiff_cancel_left hdisj
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hIJ, heI⟩
        have hIJ' : I ⊆ J := Finset.mem_powerset.mp hIJ
        have hc1 := Finset.card_sdiff_add_card_eq_card hsub
        have hc2 := Finset.card_sdiff_add_card_eq_card heI
        have hcard_eq : J.card - I.card = (J \ e.support).card - (I \ e.support).card := by omega
        rw [hcard_eq]
    rw [hsum, alternating_powerset_sum]
    by_cases heq : e.support = J
    · have hemp : J \ e.support = ∅ := by rw [heq, Finset.sdiff_self]
      rw [ite_eq_left hemp, ite_eq_left heq]
    · have hne : J \ e.support ≠ ∅ := by
        intro hemp
        exact heq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rw [ite_eq_right hne, ite_eq_right heq]
  · have hne : e.support ≠ J := fun h => hsub (h ▸ Finset.Subset.refl J)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hnot : ¬ e.support ⊆ I := fun h => hsub (h.trans (Finset.mem_powerset.mp hI))
    rw [ite_eq_right hnot, mul_zero]

/-- Boolean cube alternating sum identity (Section 2): for any polynomial `P` of total degree
    at most `|J|`, the alternating sum of `P` over the Boolean cube `J.powerset` equals
    the squarefree coefficient `P.coeff (sqfreeDeg J)`. -/
lemma boolean_cube_alternating_sum {R : Type*} [CommRing R] {m : ℕ}
    (J : Finset (Fin m)) (P : MvPolynomial (Fin m) R) (hdeg : P.totalDegree ≤ J.card) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (J.card - I.card) *
        MvPolynomial.eval (fun j => if j ∈ I then (1 : R) else 0) P =
      P.coeff (SqZeroAlg.sqfreeDeg J) := by
  have heval : ∀ I : Finset (Fin m),
      MvPolynomial.eval (fun j => if j ∈ I then (1 : R) else 0) P =
        ∑ e ∈ P.support, P.coeff e *
          ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j) := by
    intro I
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    symm
    refine Finset.prod_subset (Finset.subset_univ e.support) fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ P.support,
      ∑ I ∈ J.powerset,
          (-1 : R) ^ (J.card - I.card) *
            (P.coeff e * ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
        if e = SqZeroAlg.sqfreeDeg J then P.coeff e else 0 := by
    intro e he
    have hpull :
        ∑ I ∈ J.powerset,
            (-1 : R) ^ (J.card - I.card) *
              (P.coeff e * ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j)) =
          P.coeff e * ∑ I ∈ J.powerset,
            (-1 : R) ^ (J.card - I.card) *
              ∏ j ∈ e.support, (if j ∈ I then (1 : R) else 0) ^ (e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hpull, boolean_cube_monomial_sum]
    have hle : (e.sum fun _ k => k) ≤ J.card :=
      (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he).trans hdeg
    by_cases heq : e = SqZeroAlg.sqfreeDeg J
    · subst heq
      have hsupp : (SqZeroAlg.sqfreeDeg J).support = J := by
        ext j; simp [Finsupp.mem_support_iff, SqZeroAlg.sqfreeDeg_apply]
      rw [ite_eq_left hsupp, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right heq]
      by_cases hsupp : e.support = J
      · exfalso
        apply heq
        have hsum_le : ∑ j ∈ e.support, e j ≤ ∑ _j ∈ e.support, (1 : ℕ) := by
          simpa [Finsupp.sum, hsupp] using hle
        have h1_le : ∀ j ∈ e.support, 1 ≤ e j := fun j hj =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hsum_ge : ∑ _j ∈ e.support, (1 : ℕ) ≤ ∑ j ∈ e.support, e j :=
          Finset.sum_le_sum h1_le
        have hsum_eq : ∑ j ∈ e.support, e j = ∑ _j ∈ e.support, (1 : ℕ) :=
          le_antisymm hsum_le hsum_ge
        have hall1 : ∀ j ∈ e.support, e j = 1 := by
          intro j hj
          have hlt_false : ¬ (1 < e j) := by
            intro hlt
            have hstrict : ∑ _k ∈ e.support, (1 : ℕ) < ∑ k ∈ e.support, e k :=
              Finset.sum_lt_sum h1_le ⟨j, hj, hlt⟩
            omega
          have := h1_le j hj
          omega
        ext j
        rw [SqZeroAlg.sqfreeDeg_apply, ← hsupp]
        by_cases hj : j ∈ e.support
        · rw [ite_eq_left hj, hall1 j hj]
        · rw [ite_eq_right hj]
          exact Finsupp.notMem_support_iff.mp hj
      · rw [ite_eq_right hsupp, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : SqZeroAlg.sqfreeDeg J ∈ P.support
  · rw [Finset.sum_eq_single (SqZeroAlg.sqfreeDeg J)]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro e he
      have hne : e ≠ SqZeroAlg.sqfreeDeg J := fun h => hmem (h ▸ he)
      simp [hne]

/-- A sub-indexed family `J` of vectors `v` is an additive basis of `𝔽_p^n` if its subset sums
    fill the entire ambient space. -/
def IsAdditiveBasis {p n m : ℕ} (v : Fin m → (Fin n → ZMod p)) (J : Finset (Fin m)) : Prop :=
  ∀ y : Fin n → ZMod p, ∃ I ⊆ J, ∑ j ∈ I, v j = y

/-- Section 2 reduction (Theorem 1 assuming Theorem 2): if `∏_i u_i^{p-1} ≠ 0` in `SqZeroAlg`,
    there exists a subset `J` of size `n(p - 1)` that remains an additive basis under every
    individual nonzero rescaling of its vectors. -/
theorem theorem1_from_product {p n m : ℕ} (hp : p.Prime)
    (v : Fin m → (Fin n → ZMod p))
    (hprod : prodPow p (fun i j => v j i) ≠ 0) :
    ∃ J : Finset (Fin m), J.card = n * (p - 1) ∧
      ∀ c : Fin m → ZMod p, (∀ j ∈ J, c j ≠ 0) →
        IsAdditiveBasis (fun j => c j • v j) J := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hex : ∃ J : Finset (Fin m), (prodPow p (fun i j => v j i)).coeff J ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hprod
    ext S
    exact hall S
  obtain ⟨J, hJne⟩ := hex
  have hJcard : J.card = n * (p - 1) := by
    by_contra hne
    exact hJne (prodPow_isHomog p (fun i j => v j i) J hne)
  refine ⟨J, hJcard, fun c hc y => ?_⟩
  let u' : Fin n → Fin m → ZMod p := fun i j => c j * v j i
  have hprod'_ne : (prodPow p u').coeff J ≠ 0 := by
    rw [show u' = (fun i j => c j * v j i) from rfl, prodPow_scale_coeff]
    refine mul_ne_zero ?_ hJne
    exact Finset.prod_ne_zero_iff.mpr hc
  let Fy : MvPolynomial (Fin m) (ZMod p) := targetPoly (p - 1) u' y
  have hdeg : Fy.totalDegree ≤ J.card := by
    rw [hJcard]
    exact targetPoly_totalDegree_le hq u' y
  have hsum_deg : (SqZeroAlg.sqfreeDeg J).sum (fun _ k => k) = J.card := by
    have hsupp : (SqZeroAlg.sqfreeDeg J).support = J := by
      ext j; simp [Finsupp.mem_support_iff, SqZeroAlg.sqfreeDeg_apply]
    rw [Finsupp.sum, hsupp]
    have h1 : ∀ j ∈ J, SqZeroAlg.sqfreeDeg J j = 1 := fun j hj => by
      rw [SqZeroAlg.sqfreeDeg_apply, ite_eq_left hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcoeff_ne : Fy.coeff (SqZeroAlg.sqfreeDeg J) ≠ 0 := by
    have htop := targetPoly_coeff_top hq u' y (d := SqZeroAlg.sqfreeDeg J) (by omega)
    rw [htop, homogProdPoly_coeff_sqfree]
    refine mul_ne_zero (pow_ne_zero n ?_) hprod'_ne
    exact neg_ne_zero.mpr one_ne_zero
  have halt := boolean_cube_alternating_sum J Fy hdeg
  have hexI : ∃ I ∈ J.powerset,
      MvPolynomial.eval (fun j => if j ∈ I then (1 : ZMod p) else 0) Fy ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : Fy.coeff (SqZeroAlg.sqfreeDeg J) = 0 := by
      rw [← halt]
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [hall I hI, mul_zero]
    exact hcoeff_ne hzero
  obtain ⟨I, hIpow, hIeval⟩ := hexI
  have hIsub : I ⊆ J := Finset.mem_powerset.mp hIpow
  refine ⟨I, hIsub, ?_⟩
  have hv_eq := eval_targetPoly_ne_zero_imp_eq (fun j => c j • v j) y
    (fun j => if j ∈ I then (1 : ZMod p) else 0) (by simpa [Fy, u'] using hIeval)
  rw [← hv_eq]
  have hsum_ite :
      ∑ j : Fin m, (if j ∈ I then (1 : ZMod p) else 0) • (c j • v j) =
      ∑ j ∈ I, c j • v j := by
    have hf : Finset.univ.filter (fun j : Fin m => j ∈ I) = I := by ext j; simp
    calc
      ∑ j : Fin m, (if j ∈ I then (1 : ZMod p) else 0) • (c j • v j)
          = ∑ j : Fin m, if j ∈ I then c j • v j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∈ I), c j • v j := by
            rw [← Finset.sum_filter]
      _ = ∑ j ∈ I, c j • v j := by rw [hf]
  exact hsum_ite.symm

/-- Direct proof of Theorem 1 for `p = 2`: from `2` bases minus at most `1` deletion, an entire
    basis survives, and the only nonzero scalar in `𝔽_2` is `1`. -/
theorem theorem1_p_eq_two {n m : ℕ}
    (B : Fin 2 → Fin n → (Fin n → ZMod 2))
    (hB : ∀ b : Fin 2, LinearIndependent (ZMod 2) (B b))
    (del : Finset (Fin 2 × Fin n))
    (hdel : del.card ≤ 1)
    (e : Fin m ≃ {q : Fin 2 × Fin n // q ∈ (Finset.univ : Finset (Fin 2 × Fin n)) \ del}) :
    ∃ J : Finset (Fin m), J.card = n * (2 - 1) ∧
      ∀ c : Fin m → ZMod 2, (∀ j ∈ J, c j ≠ 0) →
        IsAdditiveBasis (fun j => c j • B (e j).1.1 (e j).1.2) J := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb0 : ∃ b₀ : Fin 2, ∀ i : Fin n, (b₀, i) ∉ del := by
    by_contra hall
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall 0
    obtain ⟨i₁, hi₁⟩ := hall 1
    have hne : ((0 : Fin 2), i₀) ≠ ((1 : Fin 2), i₁) := by
      intro h
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst h
      exact absurd h01 (by decide)
    have hsub : ({((0 : Fin 2), i₀), ((1 : Fin 2), i₁)} : Finset (Fin 2 × Fin n)) ⊆ del := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    omega
  obtain ⟨b₀, hb₀⟩ := hb0
  let f : Fin n → Fin m := fun i =>
    e.symm ⟨(b₀, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb₀ i⟩⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    have h' := e.symm.injective h
    have h'' := congrArg (fun x => x.1.2) h'
    exact h''
  let J : Finset (Fin m) := Finset.univ.image f
  refine ⟨J, ?_, fun c hc y => ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  · have hspan : Submodule.span (ZMod 2) (Set.range (B b₀)) = ⊤ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [eq_top_iff]
        intro x _
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0]
        exact Submodule.zero_mem _
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have hcard : Fintype.card (Fin n) = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
          rw [Fintype.card_fin, Module.finrank_fin_fun]
        simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
          (basisOfLinearIndependentOfCardEqFinrank (hB b₀) hcard).span_eq
    have hy : y ∈ Submodule.span (ZMod 2) (Set.range (B b₀)) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨α, hα⟩ := hy
    have hzmod2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by
      intro z hz
      fin_cases z
      · exact absurd rfl hz
      · rfl
    let I : Finset (Fin m) := (Finset.univ.filter fun i : Fin n => α i ≠ 0).image f
    refine ⟨I, Finset.image_subset_image (Finset.filter_subset _ _), ?_⟩
    rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => α i ≠ 0),
        c (f i) • B (e (f i)).1.1 (e (f i)).1.2 = α i • B b₀ i := by
      intro i hi
      have hα1 : α i = 1 := hzmod2 (α i) (Finset.mem_filter.mp hi).2
      have hfi_mem : f i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hc1 : c (f i) = 1 := hzmod2 (c (f i)) (hc (f i) hfi_mem)
      have hef : (e (f i)).1 = (b₀, i) := by simp [f]
      rw [hc1, hα1, hef]
    rw [Finset.sum_congr rfl hterm]
    rw [← hα]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : α i = 0
    · simp [h0]
    · rw [ite_eq_left h0]

end Section2

/-! ### Part 4: Support-condition bridge for matrices, deleted bases, and list expansions -/

section SupportBridge

/-- For any basis `b` of `F^n` and any subspace `V ≤ F^n`, the number of basis vectors
    not orthogonal to `V` is at least `dim V`. -/
lemma finrank_le_card_nonzero_pairing {F : Type*} [Field F] {n : ℕ}
    (b : Fin n → (Fin n → F)) (hb : LinearIndependent F b)
    (V : Submodule F (Fin n → F)) :
    Module.finrank F V ≤
      (Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ t : Fin n, v t * b i t ≠ 0).card := by
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ t : Fin n, v t * b i t ≠ 0
  let φ : (Fin n → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v i => ∑ t : Fin n, v t * b i t
      map_add' := fun u v => by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have hspan : Submodule.span F (Set.range b) = ⊤ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [eq_top_iff]
      intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact Submodule.zero_mem _
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hcard : Fintype.card (Fin n) = Module.finrank F (Fin n → F) := by
        rw [Fintype.card_fin, Module.finrank_fin_fun]
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hb hcard).span_eq
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext s
    have hs : (Pi.single s (1 : F) : Fin n → F) ∈ Submodule.span F (Set.range b) :=
      hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hs
    obtain ⟨c, hc⟩ := hs
    have h1 : v s = ∑ t : Fin n, v t * (Pi.single s (1 : F) : Fin n → F) t := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [Pi.single_eq_of_ne hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [h1, ← hc]
    calc
      ∑ t : Fin n, v t * (∑ i : Fin n, c i • b i) t
          = ∑ t : Fin n, ∑ i : Fin n, c i * (v t * b i t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, c i * (∑ t : Fin n, v t * b i t) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, c i * (φ v i) := rfl
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hv, Pi.zero_apply, mul_zero]
  let ψ : V →ₗ[F] ({i : Fin n // i ∈ S} → F) :=
    { toFun := fun v i => φ v.1 i.1
      map_add' := fun u v => by ext i; exact congrFun (φ.map_add u.1 v.1) i.1
      map_smul' := fun r v => by ext i; exact congrFun (φ.map_smul r v.1) i.1 }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    apply hφ_inj
    rw [Submodule.coe_zero, map_zero]
    ext i
    by_cases hi : i ∈ S
    · exact congrFun hv ⟨i, hi⟩
    · by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, v.1, v.2, hne⟩)
  have hfin := LinearMap.finrank_le_finrank_of_injective hψ_inj
  simpa [Module.finrank_pi, Fintype.card_coe] using hfin

/-- General bridge from a pairing-support lower bound on `V ≤ F^n` to linear independence of the
    rows of `M` and the `B(rowSpace M)` inequality of Theorem 2. -/
lemma rowSpace_support_cond_of_pairing {F : Type*} [Field F] {p n m : ℕ} (hp : 2 ≤ p)
    (M : Matrix (Fin n) (Fin m) F)
    (hcond : ∀ V : Submodule F (Fin n → F), V ≠ ⊥ →
      (2 * Module.finrank F V - 1) * (p - 1) ≤
        (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card) :
    LinearIndependent F (fun i : Fin n => fun j : Fin m => M i j) ∧
      2 * (p - 1) * n < BU p (rowSpace M) + p := by
  let f : (Fin n → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun v j => ∑ i : Fin n, v i * M i j
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hvne
    let V : Submodule F (Fin n → F) := Submodule.span F {v}
    have hVne : V ≠ ⊥ := by
      intro hbot
      have hmem : v ∈ V := Submodule.subset_span (Set.mem_singleton v)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hvne hmem
    have hVpos : 1 ≤ Module.finrank F V := by
      have hne0 : Module.finrank F V ≠ 0 := fun hz => hVne (Submodule.finrank_eq_zero.mp hz)
      omega
    have hge := hcond V hVne
    have hpos : 0 < (Finset.univ.filter fun j : Fin m =>
        ∃ w ∈ V, ∑ i : Fin n, w i * M i j ≠ 0).card := by
      have h3 : 0 < (2 * Module.finrank F V - 1) * (p - 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨w, hwV, hwne⟩ := (Finset.mem_filter.mp hj).2
    rw [Submodule.mem_span_singleton] at hwV
    obtain ⟨α, rfl⟩ := hwV
    apply hwne
    have hfj : f v j = 0 := congrFun hv j
    calc
      ∑ i : Fin n, (α • v) i * M i j = α * f v j := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hfj, mul_zero]
  have hli : LinearIndependent F (fun i : Fin n => fun j : Fin m => M i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfc : f c = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hc0 : c = 0 := hf_inj (by rw [hfc, map_zero])
    exact fun i => congrFun hc0 i
  have hrange : LinearMap.range f = rowSpace M := by
    ext w
    simp only [LinearMap.mem_range, rowSpace, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext j
      simp [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext j
      simp [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfinU : Module.finrank F (rowSpace M) = n := by
    rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hli, ?_⟩
  have hbu : 2 * (p - 1) * Module.finrank F (rowSpace M) < BU p (rowSpace M) + p := by
    rw [BU_gt_iff hp (rowSpace M)]
    intro W hWU hWne
    let V : Submodule F (Fin n → F) := W.comap f
    have hmap : Submodule.map f V = W := by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_comap, V]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hw
        have hw_range : w ∈ LinearMap.range f := hrange ▸ hWU hw
        rcases hw_range with ⟨v, rfl⟩
        exact ⟨v, hw, rfl⟩
    have hVne : V ≠ ⊥ := by
      intro hbot
      apply hWne
      rw [← hmap, hbot, Submodule.map_bot]
    have hfinVW : Module.finrank F V = Module.finrank F W := by
      rw [← hmap]
      have hdom : LinearMap.range (f.domRestrict V) = Submodule.map f V := by
        ext w; simp [Submodule.mem_map]
      rw [← hdom]
      exact (LinearEquiv.ofInjective (f.domRestrict V)
        (fun a b h => Subtype.ext (hf_inj h))).finrank_eq
    have hsupp : subspaceSupp W =
        Finset.univ.filter (fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0) := by
      ext j
      simp only [subspaceSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hwj⟩
        rw [← hmap, Submodule.mem_map] at hw
        rcases hw with ⟨v, hv, rfl⟩
        exact ⟨v, hv, hwj⟩
      · rintro ⟨v, hv, hvj⟩
        exact ⟨f v, hmap ▸ Submodule.mem_map_of_mem hv, hvj⟩
    rw [hsupp, ← hfinVW]
    exact hcond V hVne
  rwa [hfinU] at hbu

/-- Section 2 support condition for `2p - 2` bases of `𝔽_p^n` minus at most `p - 1` deletions:
    the remaining column matrix has linearly independent rows and satisfies
    `2(p - 1)n < B(rowSpace M) + p`. -/
lemma bases_deletion_support_cond {p n m : ℕ} [Fact p.Prime]
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1)
    (e : Fin m ≃
      {q : Fin (2 * p - 2) × Fin n //
        q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del}) :
    let M : Matrix (Fin n) (Fin m) (ZMod p) :=
      Matrix.of fun i j => B (e j).1.1 (e j).1.2 i
    LinearIndependent (ZMod p) (fun i : Fin n => fun j : Fin m => M i j) ∧
      2 * (p - 1) * n < BU p (rowSpace M) + p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro M
  refine rowSpace_support_cond_of_pairing hp M fun V hVne => ?_
  set r := Module.finrank (ZMod p) V
  have hr : 1 ≤ r := by
    have hne0 : r ≠ 0 := fun hz => hVne (Submodule.finrank_eq_zero.mp hz)
    omega
  let Sall : Finset (Fin (2 * p - 2) × Fin n) :=
    Finset.univ.filter fun q => ∃ v ∈ V, ∑ i : Fin n, v i * B q.1 q.2 i ≠ 0
  have hSall_card : (2 * p - 2) * r ≤ Sall.card := by
    have hfib : Sall.card =
        ∑ b : Fin (2 * p - 2),
          (Finset.univ.filter fun t : Fin n =>
            ∃ v ∈ V, ∑ i : Fin n, v i * B b t i ≠ 0).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := Sall) (t := (Finset.univ : Finset (Fin (2 * p - 2))))
        (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqb⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := (Finset.mem_filter.mp hqS).2
        simpa [hqb] using this
      · intro q₁ hq₁ q₂ hq₂ heq
        have hb₁ := (Finset.mem_filter.mp hq₁).2
        have hb₂ := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext (hb₁.trans hb₂.symm) heq
      · intro t ht
        refine ⟨(b, t), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩
    rw [hfib]
    calc
      (2 * p - 2) * r = ∑ _b : Fin (2 * p - 2), r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ b : Fin (2 * p - 2),
            (Finset.univ.filter fun t : Fin n =>
              ∃ v ∈ V, ∑ i : Fin n, v i * B b t i ≠ 0).card := by
          refine Finset.sum_le_sum fun b _ => ?_
          convert finrank_le_card_nonzero_pairing (B b) (hB b) V using 2
          ext; simp
  have hsdiff_card : Sall.card ≤ (Sall \ del).card + del.card := by
    have hsub : Sall ⊆ (Sall \ del) ∪ del := by
      intro q hq
      by_cases hqd : q ∈ del
      · exact Finset.mem_union_right _ hqd
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hqd⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hrem_eq :
      (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card =
        (Sall \ del).card := by
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_sdiff.mp (e j).2).2⟩
      simpa [M] using (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqdel⟩
      have hqrem : q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqdel⟩
      refine ⟨e.symm ⟨q, hqrem⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpair := (Finset.mem_filter.mp hqS).2
      simpa [M] using hpair
  have halg : (2 * r - 1) * (p - 1) + (p - 1) = (2 * p - 2) * r := by
    zify [hr, show 1 ≤ p by omega, show 1 ≤ 2 * r by omega, show 2 ≤ 2 * p by omega]
    ring
  have hgoal_eq :
      (Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * M i j ≠ 0).card =
        (Sall \ del).card := hrem_eq
  calc
    (2 * r - 1) * (p - 1) ≤ (Sall \ del).card := by omega
    _ = _ := by rw [← hgoal_eq]; congr 1; ext; simp

/-- Section 8 support condition for arbitrary coefficient lists: expanding each vector `a_j`
    into `c_j = |X_j| - 1` copies gives a matrix `M_exp` with linearly independent rows and
    `2(p - 1)n < B(rowSpace M_exp) + p`. -/
lemma list_support_cond {p n m m' : ℕ} [Fact p.Prime]
    (a : Fin m → (Fin n → ZMod p))
    (X : Fin m → Finset (ZMod p))
    (e : Fin m' ≃ (Σ j : Fin m, Fin ((X j).card - 1)))
    (hcond : ∀ V : Submodule (ZMod p) (Fin n → ZMod p), V ≠ ⊥ →
      (2 * Module.finrank (ZMod p) V - 1) * (p - 1) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * a j i ≠ 0),
          ((X j).card - 1)) :
    let M_exp : Matrix (Fin n) (Fin m') (ZMod p) :=
      Matrix.of fun i q => a (e q).1 i
    LinearIndependent (ZMod p) (fun i : Fin n => fun q : Fin m' => M_exp i q) ∧
      2 * (p - 1) * n < BU p (rowSpace M_exp) + p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro M_exp
  refine rowSpace_support_cond_of_pairing hp M_exp fun V hVne => ?_
  let S : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * a j i ≠ 0
  have hcard :
      (Finset.univ.filter fun q : Fin m' => ∃ v ∈ V, ∑ i : Fin n, v i * M_exp i q ≠ 0).card =
        ∑ j ∈ S, ((X j).card - 1) := by
    have hsigma : (S.sigma fun j => (Finset.univ : Finset (Fin ((X j).card - 1)))).card =
        ∑ j ∈ S, ((X j).card - 1) := by
      simp [Finset.card_sigma]
    rw [← hsigma]
    refine Finset.card_bij (fun q _ => e q) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simpa [M_exp] using (Finset.mem_filter.mp hq).2
    · intro q₁ _ q₂ _ heq
      exact e.injective heq
    · intro x hx
      rw [Finset.mem_sigma] at hx
      refine ⟨e.symm x, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [M_exp] using (Finset.mem_filter.mp hx.1).2
  calc
    (2 * Module.finrank (ZMod p) V - 1) * (p - 1) ≤ ∑ j ∈ S, ((X j).card - 1) := hcond V hVne
    _ = _ := by rw [← hcard]; congr 1; ext; simp

end SupportBridge

/-! ### Part 5: Section 8 — Lagrange extraction, duplication substitution, and Corollary 8 -/

section Section8

private lemma poly_sum_coeff {F : Type*} [Semiring F] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial F) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Univariate Lagrange functional on monomials `x^k` (`k ≤ d`) over any set `Y` of size `d + 1`. -/
lemma lagrange_eval_pow {F : Type*} [Field F] {d k : ℕ} (hk : k ≤ d)
    (Y : Finset F) (hY : Y.card = d + 1) :
    ∑ α ∈ Y, (α ^ k) / (∏ β ∈ Y.erase α, (α - β)) = if k = d then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial F) ^ k).degree < (Y.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, hY]
    exact_mod_cast (Nat.lt_succ_of_le hk)
  have hinterp := Lagrange.eq_interpolate (v := id) (s := Y) Function.injective_id.injOn hdeg
  have hcoeff := congrArg (fun f : Polynomial F => f.coeff d) hinterp
  rw [Polynomial.coeff_X_pow] at hcoeff
  rw [Lagrange.interpolate_apply, poly_sum_coeff] at hcoeff
  simp only [id_eq] at hcoeff
  have hrhs :
      ∑ α ∈ Y, (Polynomial.C (((Polynomial.X : Polynomial F) ^ k).eval α) *
        Lagrange.basis Y id α).coeff d =
      ∑ α ∈ Y, (α ^ k) / (∏ β ∈ Y.erase α, (α - β)) := by
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hnat : (Lagrange.basis Y id α).natDegree = d := by
      rw [Lagrange.natDegree_basis Function.injective_id.injOn hα, hY]
      omega
    have hlc := Lagrange.leadingCoeff_basis Function.injective_id.injOn hα
    rw [← hnat]
    change α ^ k * (Lagrange.basis Y id α).leadingCoeff = _
    rw [hlc, div_eq_mul_inv]
    rfl
  rw [hrhs] at hcoeff
  rw [← hcoeff]
  by_cases h : k = d
  · subst h; simp
  · have h' : d ≠ k := Ne.symm h
    simp [h, h']

/-- Multivariate product of univariate Lagrange functionals extracts `P.coeff d` whenever
    `P.totalDegree ≤ ∑ j, d j` and `|Y j| = d j + 1`. -/
lemma mv_lagrange_extract {F : Type*} [Field F] {m : ℕ}
    (d : Fin m →₀ ℕ) (Y : Fin m → Finset F)
    (hY : ∀ j : Fin m, (Y j).card = d j + 1)
    (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d.sum fun _ k => k) :
    ∑ x ∈ Fintype.piFinset Y,
        (∏ j : Fin m, (∏ β ∈ (Y j).erase (x j), (x j - β))⁻¹) * MvPolynomial.eval x P =
      P.coeff d := by
  have heval : ∀ x : Fin m → F,
      MvPolynomial.eval x P = ∑ e ∈ P.support, P.coeff e * ∏ j : Fin m, (x j) ^ (e j) := by
    intro x
    rw [MvPolynomial.eval_eq']
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ P.support,
      ∑ x ∈ Fintype.piFinset Y,
          (∏ j : Fin m, (∏ β ∈ (Y j).erase (x j), (x j - β))⁻¹) *
            (P.coeff e * ∏ j : Fin m, (x j) ^ (e j)) =
        if e = d then P.coeff e else 0 := by
    intro e he
    have hpull :
        ∑ x ∈ Fintype.piFinset Y,
            (∏ j : Fin m, (∏ β ∈ (Y j).erase (x j), (x j - β))⁻¹) *
              (P.coeff e * ∏ j : Fin m, (x j) ^ (e j)) =
          P.coeff e * ∑ x ∈ Fintype.piFinset Y,
            ∏ j : Fin m, ((x j) ^ (e j) / (∏ β ∈ (Y j).erase (x j), (x j - β))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_comm]
    have hswap :
        ∑ x ∈ Fintype.piFinset Y,
          ∏ j : Fin m, ((x j) ^ (e j) / (∏ β ∈ (Y j).erase (x j), (x j - β))) =
        ∏ j : Fin m, ∑ α ∈ Y j, (α ^ (e j) / (∏ β ∈ (Y j).erase α, (α - β))) :=
      (Finset.prod_univ_sum Y (fun j α => α ^ (e j) / (∏ β ∈ (Y j).erase α, (α - β)))).symm
    rw [hpull, hswap]
    by_cases hed : e = d
    · subst hed
      rw [ite_eq_left rfl]
      have hprod1 :
          ∏ j : Fin m, ∑ α ∈ Y j, (α ^ (e j)) / (∏ β ∈ (Y j).erase α, (α - β)) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [lagrange_eval_pow le_rfl (Y j) (hY j), ite_eq_left rfl]
      rw [hprod1, mul_one]
    · rw [ite_eq_right hed]
      have he_le : (e.sum fun _ k => k) ≤ (d.sum fun _ k => k) :=
        (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he).trans hdeg
      have hsum_e : (e.sum fun _ k => k) = ∑ j : Fin m, e j := by
        rw [Finsupp.sum]
        refine Finset.sum_subset (Finset.subset_univ e.support) fun j _ hj =>
          Finsupp.notMem_support_iff.mp hj
      have hsum_d : (d.sum fun _ k => k) = ∑ j : Fin m, d j := by
        rw [Finsupp.sum]
        refine Finset.sum_subset (Finset.subset_univ d.support) fun j _ hj =>
          Finsupp.notMem_support_iff.mp hj
      rw [hsum_e, hsum_d] at he_le
      have hex_lt : ∃ j₀ : Fin m, e j₀ < d j₀ := by
        by_contra hnot
        push Not at hnot
        apply hed
        ext j
        have hge : ∑ k : Fin m, d k ≤ ∑ k : Fin m, e k :=
          Finset.sum_le_sum fun k _ => hnot k
        have heq_sum : ∑ k : Fin m, e k = ∑ k : Fin m, d k := le_antisymm he_le hge
        have hlt_false : ¬ (d j < e j) := by
          intro hlt
          have hstrict : ∑ k : Fin m, d k < ∑ k : Fin m, e k :=
            Finset.sum_lt_sum (fun k _ => hnot k) ⟨j, Finset.mem_univ j, hlt⟩
          omega
        have := hnot j
        omega
      obtain ⟨j₀, hj₀⟩ := hex_lt
      have hprod0 :
          ∏ j : Fin m, ∑ α ∈ Y j, (α ^ (e j)) / (∏ β ∈ (Y j).erase α, (α - β)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [lagrange_eval_pow (le_of_lt hj₀) (Y j₀) (hY j₀), ite_eq_right (ne_of_lt hj₀)]
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro e he
      have hne : e ≠ d := fun h => hmem (h ▸ he)
      simp [hne]

/-- Disjoint-fiber product coefficient formula in `SqZeroAlg`. -/
private lemma sqZero_prod_disjoint_fibers {R : Type*} [CommRing R] {m m' : ℕ}
    (π : Fin m' → Fin m) (f : Fin m → SqZeroAlg R m')
    (hsupp : ∀ j T, (f j).coeff T ≠ 0 → ∀ q ∈ T, π q = j) :
    ∀ (s : Finset (Fin m)),
      (∀ T, (∏ j ∈ s, f j).coeff T ≠ 0 → ∀ q ∈ T, π q ∈ s) ∧
      (∀ T, (∀ q ∈ T, π q ∈ s) →
        (∏ j ∈ s, f j).coeff T = ∏ j ∈ s, (f j).coeff (T.filter fun q => π q = j)) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_⟩
      · intro T hT q hq
        rw [Finset.prod_empty, SqZeroAlg.one_coeff] at hT
        have hTe : T = ∅ := by
          by_contra hne
          exact hT (ite_eq_right hne)
        subst hTe
        exact absurd hq (Finset.notMem_empty q)
      · intro T hT
        have hTe : T = ∅ := by
          ext q
          simp only [Finset.notMem_empty, iff_false]
          intro hq
          exact Finset.notMem_empty (π q) (hT q hq)
        subst hTe
        simp
  | insert a s ha ih =>
      obtain ⟨ih_supp, ih_coeff⟩ := ih
      refine ⟨?_, ?_⟩
      · intro T hT q hq
        rw [Finset.prod_insert ha, SqZeroAlg.mul_coeff] at hT
        have hex : ∃ I ∈ T.powerset,
            (f a).coeff I * (∏ j ∈ s, f j).coeff (T \ I) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hT (Finset.sum_eq_zero hall)
        obtain ⟨I, _, hIne⟩ := hex
        by_cases hqI : q ∈ I
        · have hpa := hsupp a I (left_ne_zero_of_mul hIne) q hqI
          rw [hpa]
          exact Finset.mem_insert_self a s
        · have hps := ih_supp (T \ I) (right_ne_zero_of_mul hIne) q
            (Finset.mem_sdiff.mpr ⟨hq, hqI⟩)
          exact Finset.mem_insert_of_mem hps
      · intro T hT
        rw [Finset.prod_insert ha, SqZeroAlg.mul_coeff, Finset.prod_insert ha]
        let Ta : Finset (Fin m') := T.filter fun q => π q = a
        rw [Finset.sum_eq_single Ta]
        · have hsub_s : ∀ q ∈ T \ Ta, π q ∈ s := by
            intro q hq
            rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqTa⟩
            have hqins := hT q hqT
            rw [Finset.mem_insert] at hqins
            rcases hqins with hpa | hps
            · exact absurd (Finset.mem_filter.mpr ⟨hqT, hpa⟩) hqTa
            · exact hps
          rw [ih_coeff (T \ Ta) hsub_s]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          congr 1
          ext q
          simp only [Finset.mem_filter, Finset.mem_sdiff, Ta]
          constructor
          · rintro ⟨⟨hqT, _⟩, hqj⟩; exact ⟨hqT, hqj⟩
          · rintro ⟨hqT, hqj⟩
            refine ⟨⟨hqT, fun h => ha ?_⟩, hqj⟩
            rw [← h.2, hqj]
            exact hj
        · intro I hI hITa
          by_contra hne
          apply hITa
          have hI_sub : I ⊆ T := Finset.mem_powerset.mp hI
          have h1 := hsupp a I (left_ne_zero_of_mul hne)
          have h2 := ih_supp (T \ I) (right_ne_zero_of_mul hne)
          ext q
          simp only [Finset.mem_filter, Ta]
          constructor
          · intro hqI; exact ⟨hI_sub hqI, h1 q hqI⟩
          · rintro ⟨hqT, hqa⟩
            by_contra hqI
            have hps := h2 q (Finset.mem_sdiff.mpr ⟨hqT, hqI⟩)
            rw [hqa] at hps
            exact ha hps
        · intro hnot
          exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hnot

/-- Variable-duplication substitution `X_j ↦ ∑_{π q = j} X_q`. -/
def dupSubst {R : Type*} [CommRing R] {m m' : ℕ} (π : Fin m' → Fin m) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m') R :=
  MvPolynomial.aeval fun j : Fin m =>
    ∑ q ∈ Finset.univ.filter (fun q : Fin m' => π q = j), MvPolynomial.X q

private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

/-- Section 8 factorial substitution identity: for any polynomial `P` and squarefree set `S`,
    the coefficient of `sqfreeDeg S` in `dupSubst π P` equals `(∏ j, (d j)!) * P.coeff d`,
    where `d j = |{q ∈ S | π q = j}|`. -/
lemma dupSubst_coeff_sqfree {R : Type*} [CommRing R] {m m' : ℕ}
    (π : Fin m' → Fin m) (S : Finset (Fin m')) (P : MvPolynomial (Fin m) R) :
    (dupSubst π P).coeff (SqZeroAlg.sqfreeDeg S) =
      (∏ j : Fin m, (((S.filter fun q => π q = j).card).factorial : R)) *
        P.coeff (∑ j : Fin m, Finsupp.single j (S.filter fun q => π q = j).card) := by
  let d : Fin m →₀ ℕ := ∑ j : Fin m, Finsupp.single j (S.filter fun q => π q = j).card
  have hd_apply : ∀ j : Fin m, d j = (S.filter fun q => π q = j).card := by
    intro j
    dsimp only [d]
    rw [finsupp_sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Finsupp.single_eq_of_ne hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← SqZeroAlg.toSqZero_coeff_squarefree]
  let φ : MvPolynomial (Fin m) R →ₐ[R] SqZeroAlg R m' :=
    SqZeroAlg.toSqZero.comp (dupSubst π)
  change (φ P).coeff S = (∏ j : Fin m, (((S.filter fun q => π q = j).card).factorial : R)) * P.coeff d
  have hφX : ∀ j : Fin m,
      φ (MvPolynomial.X j) = SqZeroAlg.linForm (fun q : Fin m' => if π q = j then (1 : R) else 0) := by
    intro j
    simp only [φ, AlgHom.comp_apply, dupSubst, MvPolynomial.aeval_X, map_sum, SqZeroAlg.toSqZero_X]
    ext T
    rw [SqZeroAlg.sum_coeff, SqZeroAlg.linForm_coeff]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : π q = j <;> by_cases h2 : T = {q} <;> simp [h1, h2]
  induction P using MvPolynomial.induction_on' with
  | monomial k r =>
      have hφm : φ (MvPolynomial.monomial k r) =
          r • ∏ j : Fin m,
            (SqZeroAlg.linForm (fun q : Fin m' => if π q = j then (1 : R) else 0)) ^ (k j) := by
        have hmon : MvPolynomial.monomial k r =
            MvPolynomial.C r * ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (k j) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
          congr 1
          refine Finset.prod_subset (Finset.subset_univ k.support) fun j _ hj => ?_
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        rw [hmon, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def,
            map_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => by rw [map_pow, hφX j]
      rw [hφm, SqZeroAlg.smul_coeff]
      let f : Fin m → SqZeroAlg R m' := fun j =>
        (SqZeroAlg.linForm (fun q : Fin m' => if π q = j then (1 : R) else 0)) ^ (k j)
      have hf_supp : ∀ j T, (f j).coeff T ≠ 0 → ∀ q ∈ T, π q = j := by
        intro j T hT q hq
        dsimp only [f] at hT
        rw [SqZeroAlg.linForm_pow_coeff] at hT
        by_contra hne
        apply hT
        split_ifs
        · have hprod0 : (∏ x ∈ T, if π x = j then (1 : R) else 0) = 0 :=
            Finset.prod_eq_zero hq (ite_eq_right hne)
          rw [hprod0, mul_zero]
        · rfl
      have hdisj := (sqZero_prod_disjoint_fibers π f hf_supp Finset.univ).2 S
        (fun _ _ => Finset.mem_univ _)
      rw [hdisj, MvPolynomial.coeff_monomial]
      have hfactor : ∀ j : Fin m,
          (f j).coeff (S.filter fun q => π q = j) =
            if d j = k j then ((d j).factorial : R) else 0 := by
        intro j
        dsimp only [f]
        rw [SqZeroAlg.linForm_pow_coeff, ← hd_apply j]
        by_cases hjk : d j = k j
        · rw [ite_eq_left hjk, ite_eq_left hjk]
          have hprod1 : (∏ q ∈ S.filter (fun q => π q = j), if π q = j then (1 : R) else 0) = 1 :=
            Finset.prod_eq_one fun q hq => ite_eq_left (Finset.mem_filter.mp hq).2
          rw [hprod1, mul_one, hjk]
        · rw [ite_eq_right hjk, ite_eq_right hjk]
      simp_rw [hfactor]
      by_cases hkd : k = d
      · subst hkd
        rw [ite_eq_left rfl]
        have h1 : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            (if d j = d j then ((d j).factorial : R) else 0) =
              (((S.filter fun q => π q = j).card).factorial : R) := by
          intro j _; rw [ite_eq_left rfl, hd_apply j]
        rw [Finset.prod_congr rfl h1, mul_comm]
      · rw [ite_eq_right hkd, mul_zero]
        have hex : ∃ j₀ : Fin m, d j₀ ≠ k j₀ := by
          by_contra hall
          push Not at hall
          exact hkd (Finsupp.ext fun j => (hall j).symm)
        obtain ⟨j₀, hj₀⟩ := hex
        have hprod0 :
            ∏ j : Fin m, (if d j = k j then ((d j).factorial : R) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
        rw [hprod0, mul_zero]
  | add P Q ihP ihQ =>
      have hadd : (P + Q).coeff d = P.coeff d + Q.coeff d :=
        congrArg (fun f => f d) (AddMonoidAlgebra.coeff_add P Q)
      rw [map_add, SqZeroAlg.add_coeff, ihP, ihQ, hadd, mul_add]

/-- Section 8 reduction (Corollary 8 assuming Theorem 2): if `prodPow` on the expanded matrix
    (each column `a_j` repeated `|X_j| - 1` times) is nonzero, then `∑_j X_j a_j = 𝔽_p^n`. -/
theorem corollary8_from_product {p n m m' : ℕ} (hp : p.Prime)
    (a : Fin m → (Fin n → ZMod p))
    (X : Fin m → Finset (ZMod p))
    (hX : ∀ j : Fin m, (X j).Nonempty)
    (e : Fin m' ≃ (Σ j : Fin m, Fin ((X j).card - 1)))
    (hprod : prodPow p (fun i q => a (e q).1 i) ≠ 0) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin m → ZMod p, (∀ j : Fin m, x j ∈ X j) ∧ ∑ j : Fin m, x j • a j = y := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hexS : ∃ S : Finset (Fin m'), (prodPow p (fun i q => a (e q).1 i)).coeff S ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hprod
    ext S
    exact hall S
  obtain ⟨S, hSne⟩ := hexS
  have hScard : S.card = n * (p - 1) := by
    by_contra hne
    exact hSne (prodPow_isHomog p (fun i q => a (e q).1 i) S hne)
  let π : Fin m' → Fin m := fun q => (e q).1
  let d : Fin m →₀ ℕ := ∑ j : Fin m, Finsupp.single j (S.filter fun q => π q = j).card
  have hd_apply : ∀ j : Fin m, d j = (S.filter fun q => π q = j).card := by
    intro j
    dsimp only [d]
    rw [finsupp_sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Finsupp.single_eq_of_ne hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hd_le : ∀ j : Fin m, d j ≤ (X j).card - 1 := by
    intro j
    rw [hd_apply j]
    have hsub : (S.filter fun q => π q = j) ⊆ Finset.univ.filter (fun q : Fin m' => π q = j) :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    refine (Finset.card_le_card hsub).trans ?_
    have hfib_card :
        (Finset.univ : Finset (Fin ((X j).card - 1))).card =
          (Finset.univ.filter fun q : Fin m' => π q = j).card := by
      refine Finset.card_bij (fun t _ => e.symm ⟨j, t⟩) ?_ ?_ ?_
      · intro t _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π]⟩
      · intro t₁ _ t₂ _ heq
        have h' := e.symm.injective heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      · intro q hq
        have hqj : (e q).1 = j := (Finset.mem_filter.mp hq).2
        rcases heq : e q with ⟨j', t⟩
        have hjj : j' = j := by rw [← hqj, heq]
        subst hjj
        refine ⟨t, Finset.mem_univ t, ?_⟩
        rw [← heq, e.symm_apply_apply]
    rw [← hfib_card, Finset.card_univ, Fintype.card_fin]
  have hd_sum : (d.sum fun _ k => k) = n * (p - 1) := by
    have hsum_d : (d.sum fun _ k => k) = ∑ j : Fin m, d j := by
      rw [Finsupp.sum]
      refine Finset.sum_subset (Finset.subset_univ d.support) fun j _ hj =>
        Finsupp.notMem_support_iff.mp hj
    rw [hsum_d]
    simp_rw [hd_apply]
    rw [← Finset.card_eq_sum_card_fiberwise (f := π) (s := S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), hScard]
  have hsubst_eq :
      dupSubst π (homogProdPoly (p - 1) (fun i j => a j i)) =
        homogProdPoly (p - 1) (fun i q => a (e q).1 i) := by
    unfold homogProdPoly
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    congr 1
    rw [map_sum]
    have hinner :
        ∑ j : Fin m,
            dupSubst π (MvPolynomial.C (a j i) * MvPolynomial.X j) =
          ∑ j : Fin m,
            ∑ q ∈ Finset.univ.filter (fun q : Fin m' => π q = j),
              MvPolynomial.C (a (e q).1 i) * MvPolynomial.X q := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, dupSubst, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqj : (e q).1 = j := (Finset.mem_filter.mp hq).2
      rw [hqj]
    rw [hinner]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hPcoeff_ne : (homogProdPoly (p - 1) (fun i j => a j i)).coeff d ≠ 0 := by
    have hsub := dupSubst_coeff_sqfree π S (homogProdPoly (p - 1) (fun i j => a j i))
    rw [hsubst_eq, homogProdPoly_coeff_sqfree] at hsub
    exact right_ne_zero_of_mul (hsub ▸ hSne)
  intro y
  let Fy : MvPolynomial (Fin m) (ZMod p) := targetPoly (p - 1) (fun i j => a j i) y
  have hFy_deg : Fy.totalDegree ≤ d.sum fun _ k => k := by
    rw [hd_sum]
    exact targetPoly_totalDegree_le hq (fun i j => a j i) y
  have hFy_coeff : Fy.coeff d ≠ 0 := by
    rw [targetPoly_coeff_top hq (fun i j => a j i) y (by omega)]
    refine mul_ne_zero (pow_ne_zero n ?_) hPcoeff_ne
    exact neg_ne_zero.mpr one_ne_zero
  have hYex : ∀ j : Fin m, ∃ Yj : Finset (ZMod p), Yj ⊆ X j ∧ Yj.card = d j + 1 := by
    intro j
    have hle : d j + 1 ≤ (X j).card := by
      have hpos : 1 ≤ (X j).card := (hX j).card_pos
      have := hd_le j
      omega
    exact Finset.exists_subset_card_eq hle
  choose Y hYsub hYcard using hYex
  have hlag := mv_lagrange_extract d Y hYcard Fy hFy_deg
  have hex_x : ∃ x ∈ Fintype.piFinset Y, MvPolynomial.eval x Fy ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : Fy.coeff d = 0 := by
      rw [← hlag]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hall x hx, mul_zero]
    exact hFy_coeff h0
  obtain ⟨x, hxY, hxeval⟩ := hex_x
  refine ⟨x, fun j => hYsub j ((Fintype.mem_piFinset.mp hxY) j), ?_⟩
  exact eval_targetPoly_ne_zero_imp_eq a y x hxeval

/-- Combinatorial criterion for `k` bases and lists of size at least `b + 1` whenever
    `2(p - 1) ≤ k * b`. -/
lemma kb_bases_list_cond {p n k b : ℕ} [Fact p.Prime]
    (B : Fin k → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin k, LinearIndependent (ZMod p) (B t))
    (X : Fin k × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin k × Fin n, b + 1 ≤ (X q).card)
    (hkb : 2 * (p - 1) ≤ k * b)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (_hV : V ≠ ⊥) :
    (2 * Module.finrank (ZMod p) V - 1) * (p - 1) ≤
      ∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin n =>
          ∃ v ∈ V, ∑ i : Fin n, v i * B q.1 q.2 i ≠ 0),
        ((X q).card - 1) := by
  let S : Finset (Fin k × Fin n) :=
    Finset.univ.filter fun q => ∃ v ∈ V, ∑ i : Fin n, v i * B q.1 q.2 i ≠ 0
  set r := Module.finrank (ZMod p) V
  have hS_card : k * r ≤ S.card := by
    have hfib : S.card =
        ∑ t : Fin k,
          (Finset.univ.filter fun j : Fin n =>
            ∃ v ∈ V, ∑ i : Fin n, v i * B t j i ≠ 0).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := S) (t := (Finset.univ : Finset (Fin k)))
        (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqt⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [hqt] using (Finset.mem_filter.mp hqS).2
      · intro q₁ hq₁ q₂ hq₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) heq
      · intro j hj
        refine ⟨(t, j), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    rw [hfib]
    calc
      k * r = ∑ _t : Fin k, r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ t : Fin k,
            (Finset.univ.filter fun j : Fin n =>
              ∃ v ∈ V, ∑ i : Fin n, v i * B t j i ≠ 0).card := by
          refine Finset.sum_le_sum fun t _ => ?_
          convert finrank_le_card_nonzero_pairing (B t) (hB t) V using 2
          ext; simp
  have hsum_ge : S.card * b ≤ ∑ q ∈ S, ((X q).card - 1) := by
    calc
      S.card * b = ∑ _q ∈ S, b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ S, ((X q).card - 1) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have := hX q
          omega
  calc
    (2 * r - 1) * (p - 1) ≤ (2 * r) * (p - 1) := Nat.mul_le_mul_right (p - 1) (Nat.sub_le _ _)
    _ = 2 * (p - 1) * r := by ring
    _ ≤ (k * b) * r := Nat.mul_le_mul_right r hkb
    _ = (k * r) * b := by ring
    _ ≤ S.card * b := Nat.mul_le_mul_right b hS_card
    _ ≤ ∑ q ∈ S, ((X q).card - 1) := hsum_ge

/-- Reindexed `Fin m` version of `kb_bases_list_cond`, plugging directly into `list_support_cond`. -/
lemma kb_bases_list_cond_fin {p n k b m : ℕ} [Fact p.Prime]
    (B : Fin k → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin k, LinearIndependent (ZMod p) (B t))
    (X : Fin k × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin k × Fin n, b + 1 ≤ (X q).card)
    (hkb : 2 * (p - 1) ≤ k * b)
    (e : Fin m ≃ Fin k × Fin n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hV : V ≠ ⊥) :
    (2 * Module.finrank (ZMod p) V - 1) * (p - 1) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m =>
          ∃ v ∈ V, ∑ i : Fin n, v i * B (e j).1 (e j).2 i ≠ 0),
        ((X (e j)).card - 1) := by
  have h := kb_bases_list_cond B hB X hX hkb V hV
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin m =>
          ∃ v ∈ V, ∑ i : Fin n, v i * B (e j).1 (e j).2 i ≠ 0),
        ((X (e j)).card - 1) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin n =>
          ∃ v ∈ V, ∑ i : Fin n, v i * B q.1 q.2 i ≠ 0),
        ((X q).card - 1) := by
    refine Finset.sum_nbij' (fun j => e j) (fun q => e.symm q) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro q hq
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩
    · intro j _; exact e.symm_apply_apply j
    · intro q _; exact e.apply_symm_apply q
    · intro j _; rfl
  rw [hsum_eq]
  exact h

/-- Explicit bound for `p - 1` bases with 3-element lists (`k = p - 1`, `b = 2`). -/
lemma p_sub_one_bases_three_lists_bound (p : ℕ) :
    2 * (p - 1) ≤ (p - 1) * 2 := by
  omega

/-- Explicit bound for `3` bases when `p ≥ 5`: `b = ⌈2(p - 1)/3⌉ = (2(p - 1) + 2) / 3`
    satisfies both `2(p - 1) ≤ 3 * b` and `b + 1 ≤ p - 1`. -/
lemma three_bases_ceil_bound {p : ℕ} (hp5 : 5 ≤ p) :
    2 * (p - 1) ≤ 3 * ((2 * (p - 1) + 2) / 3) ∧
      (2 * (p - 1) + 2) / 3 + 1 ≤ p - 1 := by
  omega

/-- For `p ≥ 5` prime, there exists a subset of `𝔽_p^*` of size `1 + ⌈2(p - 1)/3⌉`,
    yielding representations on `3` bases using all nonzero coefficients. -/
lemma exists_nonzero_list_three_bases {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ Y : Finset (ZMod p), (∀ α ∈ Y, α ≠ 0) ∧ Y.card = (2 * (p - 1) + 2) / 3 + 1 := by
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hle : (2 * (p - 1) + 2) / 3 + 1 ≤ (Finset.univ.erase (0 : ZMod p)).card := by
    rw [hcard]
    exact (three_bases_ceil_bound hp5).2
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨Y, fun α hα => (Finset.mem_erase.mp (hYsub hα)).1, hYcard⟩

end Section8

end AdditiveBases
