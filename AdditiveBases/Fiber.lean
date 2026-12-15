/-
  AdditiveBases/Fiber.lean
  Lemma 6 of "Additive bases over prime fields via a weighted Koszul complex":
  If the zero-parameter complex `C_0(U')` has no cohomology below weight `b'`,
  then the fiber at `λ_i = β_i^p` (`β ≠ 0`) has no cohomology below weight `|S| + b'`,
  where `S = supp(∑_i β_i u_i)`.
-/
import AdditiveBases.OneDirection
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.CharP.Lemmas

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

/-! ### Section 1: Generalized Koszul differentials and basis-change conjugation -/

section BasisChange

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- A generalized differential `∑_k (a_k ε_k + b_k ι_k)` on `ExtMod R m n`. -/
def genDiff (a b : Fin n → SqZeroAlg R m) : ExtMod R m n →ₗ[R] ExtMod R m n :=
  ∑ k : Fin n, (ExtMod.mulALin (a k) ∘ₗ ExtMod.eps k + ExtMod.mulALin (b k) ∘ₗ ExtMod.iota k)

lemma genDiff_apply (a b : Fin n → SqZeroAlg R m) (x : ExtMod R m n) :
    genDiff a b x = ∑ k : Fin n, (ExtMod.mulA (a k) (ExtMod.eps k x) + ExtMod.mulA (b k) (ExtMod.iota k x)) := by
  simp [genDiff, LinearMap.sum_apply]

lemma koszulDiff_eq_genDiff (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) :
    ExtMod.koszulDiff p u τ =
      genDiff (fun i => SqZeroAlg.linForm (u i))
              (fun i => τ i • (SqZeroAlg.linForm (u i)) ^ (p - 1)) := by
  refine LinearMap.ext fun x => ?_
  rw [ExtMod.koszulDiff_apply, genDiff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ExtMod.mulA_smul_left]

/-- Elementary transvection operator `id + c (ε_i ∘ ι_j)` on `ExtMod R m n`. -/
def transvOp (i j : Fin n) (c : R) : ExtMod R m n →ₗ[R] ExtMod R m n :=
  LinearMap.id + c • (ExtMod.eps i ∘ₗ ExtMod.iota j)

private lemma transvOp_apply (i j : Fin n) (c : R) (x : ExtMod R m n) :
    transvOp i j c x = x + c • ExtMod.eps i (ExtMod.iota j x) := rfl

private lemma eps_iota_sq_of_ne {i j : Fin n} (hij : i ≠ j) (x : ExtMod R m n) :
    ExtMod.eps i (ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x))) = 0 := by
  have h1 : ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x)) =
      -ExtMod.eps i (ExtMod.iota j (ExtMod.iota j x)) := by
    have h := ExtMod.eps_iota_anticomm i j (ExtMod.iota j x)
    rw [ite_eq_right hij] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [h1, ExtMod.iota_self, map_zero, neg_zero, map_zero]

private lemma transvOp_comp_neg {i j : Fin n} (hij : i ≠ j) (c : R) (x : ExtMod R m n) :
    transvOp i j c (transvOp i j (-c) x) = x := by
  simp only [transvOp_apply, map_add, neg_smul, map_neg, map_smul,
    eps_iota_sq_of_ne hij, smul_zero, add_zero]
  abel

/-- Invertible transvection equivalence on `ExtMod R m n` for `i ≠ j`. -/
def transvEquiv {i j : Fin n} (hij : i ≠ j) (c : R) : ExtMod R m n ≃ₗ[R] ExtMod R m n :=
  LinearEquiv.ofLinearMap (transvOp i j c) (transvOp i j (-c))
    (LinearMap.ext fun x => transvOp_comp_neg hij c x)
    (LinearMap.ext fun x => by
      have h := transvOp_comp_neg hij (-c) x
      simpa using h)

private lemma transvOp_isWeight {p : ℕ} {h : ℤ} (i j : Fin n) (c : R)
    {x : ExtMod R m n} (hx : ExtMod.IsWeight p h x) :
    ExtMod.IsWeight p h (transvOp i j c x) := by
  rw [transvOp_apply]
  refine hx.add ?_
  have h1 := (hx.iota j).eps i
  have heq : h - ((p : ℤ) - 2) + ((p : ℤ) - 2) = h := sub_add_cancel _ _
  rw [heq] at h1
  exact h1.smul c

private lemma transvOp_mulA (i j : Fin n) (c : R) (g : SqZeroAlg R m) (x : ExtMod R m n) :
    transvOp i j c (ExtMod.mulA g x) = ExtMod.mulA g (transvOp i j c x) := by
  simp only [transvOp_apply, ExtMod.iota_mulA, ExtMod.eps_mulA, ExtMod.mulA_add_right,
    ExtMod.mulA_smul_right]

private lemma transvOp_conj_eps {i j : Fin n} (hij : i ≠ j) (c : R) (k : Fin n) (x : ExtMod R m n) :
    transvOp i j c (ExtMod.eps k (transvOp i j (-c) x)) =
      ExtMod.eps k x + if k = j then c • ExtMod.eps i x else 0 := by
  have hcomm : ExtMod.eps i (ExtMod.iota j (ExtMod.eps k x)) -
      ExtMod.eps k (ExtMod.eps i (ExtMod.iota j x)) =
      if k = j then ExtMod.eps i x else 0 := by
    have h1 : ExtMod.iota j (ExtMod.eps k x) = (if k = j then x else 0) - ExtMod.eps k (ExtMod.iota j x) :=
      eq_sub_of_add_eq' (ExtMod.eps_iota_anticomm k j x)
    have h2 : ExtMod.eps i (ExtMod.eps k (ExtMod.iota j x)) =
        -ExtMod.eps k (ExtMod.eps i (ExtMod.iota j x)) :=
      eq_neg_of_add_eq_zero_left (ExtMod.eps_anticomm i k (ExtMod.iota j x))
    rw [h1, map_sub, h2, sub_neg_eq_add]
    split_ifs <;> simp
  have hquad : ExtMod.eps i (ExtMod.iota j (ExtMod.eps k (ExtMod.eps i (ExtMod.iota j x)))) = 0 := by
    have h1 : ExtMod.iota j (ExtMod.eps k (ExtMod.eps i (ExtMod.iota j x))) =
        (if k = j then ExtMod.eps i (ExtMod.iota j x) else 0) -
          ExtMod.eps k (ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x))) :=
      eq_sub_of_add_eq' (ExtMod.eps_iota_anticomm k j _)
    rw [h1, map_sub]
    have h2 : ExtMod.eps i (ExtMod.eps k (ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x)))) = 0 := by
      have ha : ExtMod.eps i (ExtMod.eps k (ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x)))) =
          -ExtMod.eps k (ExtMod.eps i (ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x)))) :=
        eq_neg_of_add_eq_zero_left (ExtMod.eps_anticomm i k _)
      rw [ha, eps_iota_sq_of_ne hij, map_zero, neg_zero]
    rw [h2, sub_zero]
    split_ifs
    · rw [ExtMod.eps_self]
    · rw [map_zero]
  simp only [transvOp_apply, map_add, neg_smul, map_neg, map_smul, hquad, smul_zero, add_zero]
  have hstep : ExtMod.eps k x + c • ExtMod.eps i (ExtMod.iota j (ExtMod.eps k x)) +
      -(c • ExtMod.eps k (ExtMod.eps i (ExtMod.iota j x))) =
      ExtMod.eps k x + c • (ExtMod.eps i (ExtMod.iota j (ExtMod.eps k x)) -
        ExtMod.eps k (ExtMod.eps i (ExtMod.iota j x))) := by
    rw [smul_sub]; abel
  rw [hstep, hcomm]
  split_ifs <;> simp

private lemma transvOp_conj_iota {i j : Fin n} (hij : i ≠ j) (c : R) (k : Fin n) (x : ExtMod R m n) :
    transvOp i j c (ExtMod.iota k (transvOp i j (-c) x)) =
      ExtMod.iota k x - if k = i then c • ExtMod.iota j x else 0 := by
  have hcomm : ExtMod.eps i (ExtMod.iota j (ExtMod.iota k x)) -
      ExtMod.iota k (ExtMod.eps i (ExtMod.iota j x)) =
      -(if k = i then ExtMod.iota j x else 0) := by
    have h1 : ExtMod.iota j (ExtMod.iota k x) = -ExtMod.iota k (ExtMod.iota j x) :=
      eq_neg_of_add_eq_zero_left (ExtMod.iota_anticomm j k x)
    have h2 : ExtMod.eps i (ExtMod.iota k (ExtMod.iota j x)) =
        (if i = k then ExtMod.iota j x else 0) - ExtMod.iota k (ExtMod.eps i (ExtMod.iota j x)) :=
      eq_sub_of_add_eq (ExtMod.eps_iota_anticomm i k (ExtMod.iota j x))
    rw [h1, map_neg, h2]
    by_cases hki : k = i
    · subst hki; simp
    · have hik : ¬i = k := fun h => hki h.symm
      simp [hki, hik]
  have hquad : ExtMod.eps i (ExtMod.iota j (ExtMod.iota k (ExtMod.eps i (ExtMod.iota j x)))) = 0 := by
    have h1 : ExtMod.iota j (ExtMod.iota k (ExtMod.eps i (ExtMod.iota j x))) =
        -ExtMod.iota k (ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x))) :=
      eq_neg_of_add_eq_zero_left (ExtMod.iota_anticomm j k _)
    have h2 : ExtMod.iota j (ExtMod.eps i (ExtMod.iota j x)) =
        -ExtMod.eps i (ExtMod.iota j (ExtMod.iota j x)) := by
      have h := ExtMod.eps_iota_anticomm i j (ExtMod.iota j x)
      rw [ite_eq_right hij] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [h1, h2, ExtMod.iota_self, map_zero, neg_zero, map_zero, neg_zero, map_zero]
  simp only [transvOp_apply, map_add, neg_smul, map_neg, map_smul, hquad, smul_zero, add_zero]
  have hstep : ExtMod.iota k x + c • ExtMod.eps i (ExtMod.iota j (ExtMod.iota k x)) +
      -(c • ExtMod.iota k (ExtMod.eps i (ExtMod.iota j x))) =
      ExtMod.iota k x + c • (ExtMod.eps i (ExtMod.iota j (ExtMod.iota k x)) -
        ExtMod.iota k (ExtMod.eps i (ExtMod.iota j x))) := by
    rw [smul_sub]; abel
  rw [hstep, hcomm, smul_neg, sub_eq_add_neg]
  split_ifs <;> simp

private lemma transvOp_conj_genDiff {i j : Fin n} (hij : i ≠ j) (c : R)
    (a b : Fin n → SqZeroAlg R m) (x : ExtMod R m n) :
    transvOp i j c (genDiff a b (transvOp i j (-c) x)) =
      genDiff (fun k => a k + if k = i then c • a j else 0)
              (fun k => b k - if k = j then c • b i else 0) x := by
  rw [genDiff_apply, genDiff_apply, map_sum]
  have h1 : ∑ k : Fin n, transvOp i j c (ExtMod.mulA (a k) (ExtMod.eps k (transvOp i j (-c) x)) +
      ExtMod.mulA (b k) (ExtMod.iota k (transvOp i j (-c) x))) =
      (∑ k : Fin n, ExtMod.mulA (a k) (ExtMod.eps k x)) +
      ExtMod.mulA (c • a j) (ExtMod.eps i x) +
      ((∑ k : Fin n, ExtMod.mulA (b k) (ExtMod.iota k x)) -
       ExtMod.mulA (c • b i) (ExtMod.iota j x)) := by
    have hsplit : ∀ k : Fin n,
        transvOp i j c (ExtMod.mulA (a k) (ExtMod.eps k (transvOp i j (-c) x)) +
          ExtMod.mulA (b k) (ExtMod.iota k (transvOp i j (-c) x))) =
        (ExtMod.mulA (a k) (ExtMod.eps k x) +
          if k = j then ExtMod.mulA (c • a j) (ExtMod.eps i x) else 0) +
        (ExtMod.mulA (b k) (ExtMod.iota k x) -
          if k = i then ExtMod.mulA (c • b i) (ExtMod.iota j x) else 0) := by
      intro k
      rw [map_add, transvOp_mulA, transvOp_mulA, transvOp_conj_eps hij, transvOp_conj_iota hij,
          ExtMod.mulA_add_right, sub_eq_add_neg (ExtMod.iota k x), ExtMod.mulA_add_right]
      congr 1
      · congr 1
        split_ifs with hkj
        · subst hkj; rw [ExtMod.mulA_smul_right, ExtMod.mulA_smul_left]
        · rw [ExtMod.mulA_zero_right]
      · rw [sub_eq_add_neg]
        congr 1
        have hneg : ∀ y : ExtMod R m n, ExtMod.mulA (b k) (-y) = -ExtMod.mulA (b k) y := fun y => by
          have := ExtMod.mulA_add_right (b k) y (-y)
          rw [add_neg_cancel, ExtMod.mulA_zero_right] at this
          exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg]
        congr 1
        split_ifs with hki
        · subst hki; rw [ExtMod.mulA_smul_right, ExtMod.mulA_smul_left]
        · rw [ExtMod.mulA_zero_right]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h1]
  have h2 : ∑ k : Fin n, (ExtMod.mulA (a k + if k = i then c • a j else 0) (ExtMod.eps k x) +
      ExtMod.mulA (b k - if k = j then c • b i else 0) (ExtMod.iota k x)) =
      (∑ k : Fin n, ExtMod.mulA (a k) (ExtMod.eps k x)) +
      ExtMod.mulA (c • a j) (ExtMod.eps i x) +
      ((∑ k : Fin n, ExtMod.mulA (b k) (ExtMod.iota k x)) -
       ExtMod.mulA (c • b i) (ExtMod.iota j x)) := by
    have hsplit : ∀ k : Fin n,
        ExtMod.mulA (a k + if k = i then c • a j else 0) (ExtMod.eps k x) +
          ExtMod.mulA (b k - if k = j then c • b i else 0) (ExtMod.iota k x) =
        (ExtMod.mulA (a k) (ExtMod.eps k x) +
          if k = i then ExtMod.mulA (c • a j) (ExtMod.eps i x) else 0) +
        (ExtMod.mulA (b k) (ExtMod.iota k x) -
          if k = j then ExtMod.mulA (c • b i) (ExtMod.iota j x) else 0) := by
      intro k
      rw [ExtMod.mulA_add_left, sub_eq_add_neg (b k), ExtMod.mulA_add_left]
      congr 1
      · congr 1
        split_ifs with hki
        · subst hki; rfl
        · rw [ExtMod.mulA_zero_left]
      · rw [sub_eq_add_neg]
        congr 1
        have hneg : ∀ g : SqZeroAlg R m, ExtMod.mulA (-g) (ExtMod.iota k x) = -ExtMod.mulA g (ExtMod.iota k x) :=
          fun g => by
            have := ExtMod.mulA_add_left g (-g) (ExtMod.iota k x)
            rw [add_neg_cancel, ExtMod.mulA_zero_left] at this
            exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg]
        congr 1
        split_ifs with hkj
        · subst hkj; rfl
        · rw [ExtMod.mulA_zero_left]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h2]

/-- Diagonal exterior scaling `diagAllOp D x (S, I) = (∏ i ∈ I, D i) * x (S, I)`. -/
def diagAllOp (D : Fin n → R) : ExtMod R m n →ₗ[R] ExtMod R m n where
  toFun x q := (∏ i ∈ q.2, D i) * x q
  map_add' x y := by ext ⟨S, I⟩; simp [mul_add]
  map_smul' r x := by ext ⟨S, I⟩; simp [mul_left_comm]

private lemma diagAllOp_apply (D : Fin n → R) (x : ExtMod R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    diagAllOp D x (S, I) = (∏ i ∈ I, D i) * x (S, I) := rfl

private lemma diagAllOp_isWeight {p : ℕ} {h : ℤ} (D : Fin n → R)
    {x : ExtMod R m n} (hx : ExtMod.IsWeight p h x) :
    ExtMod.IsWeight p h (diagAllOp D x) := fun S I hne => by
  simp [diagAllOp_apply, hx S I hne]

private lemma diagAllOp_mulA (D : Fin n → R) (g : SqZeroAlg R m) (x : ExtMod R m n) :
    diagAllOp D (ExtMod.mulA g x) = ExtMod.mulA g (diagAllOp D x) := by
  ext ⟨S, I⟩
  simp only [diagAllOp_apply, ExtMod.mulA_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => by ring

section FieldBasisChange

variable {K : Type*} [Field K]

/-- Weight-preserving conjugation of `genDiff` by any invertible matrix `M : Matrix (Fin n) (Fin n) K`. -/
lemma exists_basis_change_conj {p : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    ∃ (e : ExtMod K m n ≃ₗ[K] ExtMod K m n),
      (∀ h x, ExtMod.IsWeight p h x → ExtMod.IsWeight p h (e x)) ∧
      (∀ h y, ExtMod.IsWeight p h y → ExtMod.IsWeight p h (e.symm y)) ∧
      (∀ (a b : Fin n → SqZeroAlg K m) (x : ExtMod K m n),
        e (genDiff a b (e.symm x)) =
          genDiff (fun k => ∑ j : Fin n, M k j • a j)
                  (fun k => ∑ j : Fin n, M⁻¹ j k • b j) x) := by
  let PropM : Matrix (Fin n) (Fin n) K → Prop := fun N =>
    ∃ (e : ExtMod K m n ≃ₗ[K] ExtMod K m n),
      (∀ h x, ExtMod.IsWeight p h x → ExtMod.IsWeight p h (e x)) ∧
      (∀ h y, ExtMod.IsWeight p h y → ExtMod.IsWeight p h (e.symm y)) ∧
      (∀ (a b : Fin n → SqZeroAlg K m) (x : ExtMod K m n),
        e (genDiff a b (e.symm x)) =
          genDiff (fun k => ∑ j : Fin n, N k j • a j)
                  (fun k => ∑ j : Fin n, N⁻¹ j k • b j) x)
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero PropM M hM ?_ ?_ ?_
  · -- Diagonal invertible matrix
    intro D hD
    have hDne : ∀ i : Fin n, D i ≠ 0 := by
      rw [Matrix.det_diagonal] at hD
      intro i hi
      exact hD (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let e : ExtMod K m n ≃ₗ[K] ExtMod K m n :=
      LinearEquiv.ofLinearMap (diagAllOp D) (diagAllOp (fun i => (D i)⁻¹))
        (LinearMap.ext fun x => by
          ext ⟨S, I⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, diagAllOp_apply, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, one_mul])
        (LinearMap.ext fun x => by
          ext ⟨S, I⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, diagAllOp_apply, ← mul_assoc,
            ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, (D i)⁻¹ * D i = 1 :=
            Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hDne i)
          rw [h1, one_mul])
    have hinv : (Matrix.diagonal D)⁻¹ = Matrix.diagonal (fun i => (D i)⁻¹) := by
      have hmul : Matrix.diagonal (fun i => (D i)⁻¹) * Matrix.diagonal D = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · exact inv_mul_cancel₀ (hDne i)
        · rfl
      exact Matrix.inv_eq_left_inv hmul
    refine ⟨e, fun h x hx => diagAllOp_isWeight D hx,
      fun h y hy => diagAllOp_isWeight (fun i => (D i)⁻¹) hy, fun a b x => ?_⟩
    change diagAllOp D (genDiff a b (diagAllOp (fun i => (D i)⁻¹) x)) = _
    rw [genDiff_apply, genDiff_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha_eq : ∑ j : Fin n, Matrix.diagonal D k j • a j = D k • a k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hb_eq : ∑ j : Fin n, (Matrix.diagonal D)⁻¹ j k • b j = (D k)⁻¹ • b k := by
      rw [hinv, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [ha_eq, hb_eq, map_add, diagAllOp_mulA, diagAllOp_mulA]
    have heps : diagAllOp D (ExtMod.eps k (diagAllOp (fun i => (D i)⁻¹) x)) =
        D k • ExtMod.eps k x := by
      ext ⟨S, I⟩
      simp only [diagAllOp_apply, ExtMod.eps_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ I
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hprod : (∏ i ∈ I, D i) * (∏ i ∈ I.erase k, (D i)⁻¹) = D k := by
          rw [← Finset.mul_prod_erase I D hk, mul_assoc, ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I.erase k, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, mul_one]
        calc (∏ i ∈ I, D i) * ((ExtMod.extSign k I : K) * ((∏ i ∈ I.erase k, (D i)⁻¹) * x (S, I.erase k)))
            = ((∏ i ∈ I, D i) * (∏ i ∈ I.erase k, (D i)⁻¹)) * ((ExtMod.extSign k I : K) * x (S, I.erase k)) := by ring
          _ = D k * ((ExtMod.extSign k I : K) * x (S, I.erase k)) := by rw [hprod]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, mul_zero]
    have hiota : diagAllOp D (ExtMod.iota k (diagAllOp (fun i => (D i)⁻¹) x)) =
        (D k)⁻¹ • ExtMod.iota k x := by
      ext ⟨S, I⟩
      simp only [diagAllOp_apply, ExtMod.iota_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∉ I
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hprod : (∏ i ∈ I, D i) * (∏ i ∈ insert k I, (D i)⁻¹) = (D k)⁻¹ := by
          rw [Finset.prod_insert hk, mul_left_comm, ← Finset.prod_mul_distrib]
          have h1 : ∏ i ∈ I, D i * (D i)⁻¹ = 1 :=
            Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDne i)
          rw [h1, mul_one]
        calc (∏ i ∈ I, D i) * ((ExtMod.extSign k I : K) * ((∏ i ∈ insert k I, (D i)⁻¹) * x (S, insert k I)))
            = ((∏ i ∈ I, D i) * (∏ i ∈ insert k I, (D i)⁻¹)) * ((ExtMod.extSign k I : K) * x (S, insert k I)) := by ring
          _ = (D k)⁻¹ * ((ExtMod.extSign k I : K) * x (S, insert k I)) := by rw [hprod]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, mul_zero]
    rw [heps, hiota, ExtMod.mulA_smul_right, ExtMod.mulA_smul_right,
        ExtMod.mulA_smul_left, ExtMod.mulA_smul_left]
  · -- Transvection matrix
    intro t
    refine ⟨transvEquiv t.hij t.c,
      fun h x hx => transvOp_isWeight t.i t.j t.c hx,
      fun h y hy => transvOp_isWeight t.i t.j (-t.c) hy,
      fun a b x => ?_⟩
    change transvOp t.i t.j t.c (genDiff a b (transvOp t.i t.j (-t.c) x)) = _
    rw [transvOp_conj_genDiff t.hij t.c a b x]
    have htinv : t.toMatrix⁻¹ = t.inv.toMatrix :=
      Matrix.inv_eq_left_inv t.inv_mul
    have ha_eq : (fun k => a k + if k = t.i then t.c • a t.j else 0) =
        fun k => ∑ l : Fin n, t.toMatrix k l • a l := by
      ext k S
      have hsum : ∑ l : Fin n, t.toMatrix k l • a l = a k + if k = t.i then t.c • a t.j else 0 := by
        have hmat : ∀ l : Fin n, t.toMatrix k l • a l =
            (if k = l then a l else 0) + (if k = t.i ∧ l = t.j then t.c • a l else 0) := by
          intro l
          change ((1 : Matrix (Fin n) (Fin n) K) k l + Matrix.single t.i t.j t.c k l) • a l = _
          rw [add_smul, Matrix.one_apply, Matrix.single]
          simp only [Matrix.of_apply]
          congr 1
          · split_ifs <;> simp
          · by_cases h1 : k = t.i <;> by_cases h2 : l = t.j
            · subst h1; subst h2; simp
            · have h2' : ¬(t.j = l) := fun h => h2 h.symm
              simp [h1, h2, h2']
            · have h1' : ¬(t.i = k) := fun h => h1 h.symm
              simp [h1, h1', h2]
            · have h1' : ¬(t.i = k) := fun h => h1 h.symm
              simp [h1, h1', h2]
        simp_rw [hmat, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single t.j]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ t.j) h
      rw [hsum]
    have hb_eq : (fun k => b k - if k = t.j then t.c • b t.i else 0) =
        fun k => ∑ l : Fin n, t.toMatrix⁻¹ l k • b l := by
      ext k S
      rw [htinv]
      have hsum : ∑ l : Fin n, t.inv.toMatrix l k • b l = b k - if k = t.j then t.c • b t.i else 0 := by
        have hmat : ∀ l : Fin n, t.inv.toMatrix l k • b l =
            (if l = k then b l else 0) + (if l = t.i ∧ k = t.j then (-t.c) • b l else 0) := by
          intro l
          change ((1 : Matrix (Fin n) (Fin n) K) l k + Matrix.single t.i t.j (-t.c) l k) • b l = _
          rw [add_smul, Matrix.one_apply, Matrix.single]
          simp only [Matrix.of_apply]
          congr 1
          · split_ifs <;> simp
          · by_cases h1 : l = t.i <;> by_cases h2 : k = t.j
            · subst h1; subst h2; simp
            · have h2' : ¬(t.j = k) := fun h => h2 h.symm
              simp [h1, h2, h2']
            · have h1' : ¬(t.i = l) := fun h => h1 h.symm
              simp [h1, h1', h2]
            · have h1' : ¬(t.i = l) := fun h => h1 h.symm
              simp [h1, h1', h2]
        simp_rw [hmat, Finset.sum_add_distrib]
        rw [sub_eq_add_neg]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · rw [Finset.sum_eq_single t.i]
          · simp; split_ifs <;> simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ t.i) h
      rw [hsum]
    rw [ha_eq, hb_eq]
  · -- Product of two invertible matrices
    intro A B hA hB ⟨eA, hAwt, hAinv, hAconj⟩ ⟨eB, hBwt, hBinv, hBconj⟩
    refine ⟨eB.trans eA,
      fun h x hx => hAwt h _ (hBwt h x hx),
      fun h y hy => hBinv h _ (hAinv h y hy),
      fun a b x => ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    rw [hBconj, hAconj]
    have hABinv : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
      have hA_isUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
      have hB_isUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
      have hmul : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A B, Matrix.nonsing_inv_mul A hA_isUnit,
            Matrix.one_mul, Matrix.nonsing_inv_mul B hB_isUnit]
      exact Matrix.inv_eq_left_inv hmul
    have ha_eq : (fun k => ∑ r : Fin n, A k r • ∑ s : Fin n, B r s • a s) =
        fun k => ∑ s : Fin n, (A * B) k s • a s := by
      ext k S
      simp only [SqZeroAlg.sum_coeff, SqZeroAlg.smul_coeff, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    have hb_eq : (fun k => ∑ r : Fin n, A⁻¹ r k • ∑ s : Fin n, B⁻¹ s r • b s) =
        fun k => ∑ s : Fin n, (A * B)⁻¹ s k • b s := by
      ext k S
      rw [hABinv]
      simp only [SqZeroAlg.sum_coeff, SqZeroAlg.smul_coeff, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [ha_eq, hb_eq]

end FieldBasisChange

end BasisChange

/-! ### Section 2: Polynomial Koszul syzygy -/

section PolySyzygy

variable {K : Type*} [CommRing K]

/-- Evaluate `X (Fin.last n) ↦ 0` and `X (i.castSucc) ↦ X i`. -/
private def evalLast0 {n : ℕ} : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun k : Fin (n + 1) =>
    if hk : k = Fin.last n then 0 else MvPolynomial.X (k.castPred hk)

/-- Embed `MvPolynomial (Fin n) K → MvPolynomial (Fin (n + 1)) K` along `Fin.castSucc`. -/
private def liftLast {n : ℕ} : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rename Fin.castSucc

private lemma evalLast0_X_castSucc {n : ℕ} (i : Fin n) :
    evalLast0 (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K) = MvPolynomial.X i := by
  simp [evalLast0, Fin.castSucc_ne_last]

private lemma evalLast0_X_last {n : ℕ} :
    evalLast0 (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) = 0 := by
  simp [evalLast0]

private lemma evalLast0_liftLast {n : ℕ} (P : MvPolynomial (Fin n) K) :
    evalLast0 (liftLast P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalLast0, liftLast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      simp [liftLast, evalLast0_X_castSucc]

private lemma liftLast_eq_aeval {n : ℕ} (P : MvPolynomial (Fin n) K) :
    liftLast P = MvPolynomial.aeval (fun i : Fin n => (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [liftLast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [liftLast]

private lemma liftLast_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous d) : (liftLast P).IsHomogeneous d := by
  rw [liftLast_eq_aeval]
  have h2 := MvPolynomial.IsHomogeneous.aeval hP
    (fun i : Fin n => (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K))
    (fun i => MvPolynomial.isHomogeneous_X _ _)
  simpa [mul_one] using h2

private lemma evalLast0_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : P.IsHomogeneous d) : (evalLast0 P).IsHomogeneous d := by
  let g : Fin (n + 1) → MvPolynomial (Fin n) K :=
    fun k => if hk : k = Fin.last n then 0 else MvPolynomial.X (k.castPred hk)
  have h1 : ∀ k : Fin (n + 1), (g k).IsHomogeneous 1 := by
    intro k
    dsimp only [g]
    split_ifs
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
    · exact MvPolynomial.isHomogeneous_X _ _
  have h2 := MvPolynomial.IsHomogeneous.aeval hP g h1
  simpa [evalLast0, g, mul_one] using h2

/-- Quotient by `X (Fin.last n)` on terms divisible by `X (Fin.last n)`. -/
private def divLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ s ∈ P.support,
    if 0 < s (Fin.last n) then
      MvPolynomial.monomial (s - Finsupp.single (Fin.last n) 1) (P.coeff s)
    else 0

private lemma divLast_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : P.IsHomogeneous (d + 1)) : (divLast P).IsHomogeneous d := by
  unfold divLast
  refine MvPolynomial.IsHomogeneous.sum P.support _ d fun s hs => ?_
  split_ifs with hpos
  · apply MvPolynomial.isHomogeneous_monomial
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hdeg : s.degree = d + 1 := by
      by_contra hne
      exact hcoeff (hP.coeff_eq_zero hne)
    have hle : Finsupp.single (Fin.last n) 1 ≤ s := by
      intro k
      by_cases hk : k = Fin.last n
      · subst hk; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _
    have hadd : (s - Finsupp.single (Fin.last n) 1) + Finsupp.single (Fin.last n) 1 = s :=
      tsub_add_cancel_of_le hle
    have hdeg_add : (s - Finsupp.single (Fin.last n) 1).degree +
        (Finsupp.single (Fin.last n) 1).degree = s.degree := by
      rw [← map_add Finsupp.degree, hadd]
    have hdeg1 : (Finsupp.single (Fin.last n) 1).degree = 1 := by
      change ∑ i ∈ (Finsupp.single (Fin.last n) 1).support, Finsupp.single (Fin.last n) 1 i = 1
      simp
    omega
  · exact MvPolynomial.isHomogeneous_zero _ _ d

private lemma eq_lift_evalLast0_add_X_mul_divLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) :
    P = liftLast (evalLast0 P) + MvPolynomial.X (Fin.last n) * divLast P := by
  have hP : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  have hlift : liftLast (evalLast0 P) =
      ∑ s ∈ P.support, liftLast (evalLast0 (MvPolynomial.monomial s (P.coeff s))) := by
    conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  conv_lhs => rw [hP]
  rw [hlift, divLast, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hpos : 0 < s (Fin.last n)
  · rw [ite_eq_left hpos]
    have heval0 : evalLast0 (MvPolynomial.monomial s (P.coeff s)) = 0 := by
      rw [evalLast0, MvPolynomial.aeval_monomial, Finsupp.prod]
      have hmem : Fin.last n ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [← Finset.mul_prod_erase s.support _ hmem, dite_eq_left rfl, zero_pow (by omega),
          zero_mul, mul_zero]
    rw [heval0, map_zero, zero_add, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun t => MvPolynomial.monomial t (P.coeff s)) ?_
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hk : k = Fin.last n
    · subst hk; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hk, zero_add, Nat.sub_zero]
  · rw [ite_eq_right hpos, mul_zero, add_zero]
    have hs0 : s (Fin.last n) = 0 := by omega
    rw [evalLast0, MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
    have hC : liftLast (algebraMap K (MvPolynomial (Fin n) K) (P.coeff s)) =
        MvPolynomial.C (P.coeff s) := by
      simp [liftLast]
    rw [hC, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkne : k ≠ Fin.last n := by
      intro h; subst h
      exact (Finsupp.mem_support_iff.mp hk) hs0
    rw [dite_eq_right hkne, map_pow]
    simp [liftLast, Fin.castSucc_castPred k hkne]

private lemma X_mul_eq_zero_iff {n : ℕ} (k : Fin n) (P : MvPolynomial (Fin n) K) :
    MvPolynomial.X k * P = 0 → P = 0 := by
  intro h
  ext s
  have h1 := congrArg (fun Q => Q.coeff (Finsupp.single k 1 + s)) h
  rw [MvPolynomial.coeff_X_mul] at h1
  simpa using h1

/-- Homogeneous polynomial Koszul syzygy: every homogeneous degree-`(d + 1)` relation
    `∑_k X_k C_k = 0` is a linear combination of the Koszul relations `X_j e_i - X_i e_j`
    with homogeneous degree-`d` polynomial coefficients. -/
lemma poly_koszul_syzygy :
    ∀ (n d : ℕ) (C : Fin n → MvPolynomial (Fin n) K),
      (∀ k, (C k).IsHomogeneous (d + 1)) →
      (∑ k : Fin n, MvPolynomial.X k * C k = 0) →
      ∃ F : Fin n → Fin n → MvPolynomial (Fin n) K,
        (∀ i j, (F i j).IsHomogeneous d) ∧
        ∀ k : Fin n, C k = ∑ i : Fin n, ∑ j : Fin n,
          F i j * ((if k = i then MvPolynomial.X j else 0) -
                   (if k = j then MvPolynomial.X i else 0))
  | 0, d, C, _, _ => ⟨fun i _ => i.elim0, fun i => i.elim0, fun k => k.elim0⟩
  | n + 1, d, C, hhom, hrel => by
      let last : Fin (n + 1) := Fin.last n
      let C0 : Fin n → MvPolynomial (Fin n) K := fun i => evalLast0 (C i.castSucc)
      have hC0_hom : ∀ i : Fin n, (C0 i).IsHomogeneous (d + 1) :=
        fun i => evalLast0_isHomogeneous (hhom i.castSucc)
      have hC0_rel : ∑ i : Fin n, MvPolynomial.X i * C0 i = 0 := by
        have h := congrArg evalLast0 hrel
        rw [map_zero, map_sum, Fin.sum_univ_castSucc] at h
        simp only [map_mul, evalLast0_X_castSucc, evalLast0_X_last, zero_mul, add_zero] at h
        exact h
      obtain ⟨F0, hF0_hom, hF0_eq⟩ := poly_koszul_syzygy n d C0 hC0_hom hC0_rel
      let R : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := fun k =>
        C k - ∑ a : Fin n, ∑ b : Fin n,
          liftLast (F0 a b) *
            ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
             (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))
      have hR_hom : ∀ k : Fin (n + 1), (R k).IsHomogeneous (d + 1) := by
        intro k
        refine (hhom k).sub (MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun a _ =>
          MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun b _ => ?_)
        have hterm : ((if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) -
            (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)).IsHomogeneous 1 := by
          refine MvPolynomial.IsHomogeneous.sub ?_ ?_
          · split_ifs
            · exact MvPolynomial.isHomogeneous_X _ _
            · exact MvPolynomial.isHomogeneous_zero _ _ 1
          · split_ifs
            · exact MvPolynomial.isHomogeneous_X _ _
            · exact MvPolynomial.isHomogeneous_zero _ _ 1
        exact (liftLast_isHomogeneous (hF0_hom a b)).mul hterm
      have hR_rel : ∑ k : Fin (n + 1), MvPolynomial.X k * R k = 0 := by
        have hsplit : ∑ k : Fin (n + 1), MvPolynomial.X k * R k =
            (∑ k : Fin (n + 1), MvPolynomial.X k * C k) -
            ∑ k : Fin (n + 1), MvPolynomial.X k *
              (∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [R]; rw [mul_sub]
        rw [hsplit, hrel, zero_sub, neg_eq_zero]
        have hswap : ∑ k : Fin (n + 1), MvPolynomial.X k *
            (∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
              ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
               (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) =
            ∑ a : Fin n, ∑ b : Fin n, liftLast (F0 a b) *
              ∑ k : Fin (n + 1), MvPolynomial.X k *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hswap]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hinner : ∑ k : Fin (n + 1), MvPolynomial.X k *
            ((if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) -
             (if k = b.castSucc then MvPolynomial.X a.castSucc else 0)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ k : Fin (n + 1), MvPolynomial.X k *
              (if k = a.castSucc then MvPolynomial.X b.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) =
              MvPolynomial.X a.castSucc * MvPolynomial.X b.castSucc := by
            rw [Finset.sum_eq_single a.castSucc]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : ∑ k : Fin (n + 1), MvPolynomial.X k *
              (if k = b.castSucc then MvPolynomial.X a.castSucc else (0 : MvPolynomial (Fin (n + 1)) K)) =
              MvPolynomial.X b.castSucc * MvPolynomial.X a.castSucc := by
            rw [Finset.sum_eq_single b.castSucc]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, mul_comm, sub_self]
        rw [hinner, mul_zero]
      have hR_eval0 : ∀ i : Fin n, evalLast0 (R i.castSucc) = 0 := by
        intro i
        dsimp only [R]
        rw [map_sub, map_sum]
        have hsum : ∑ a : Fin n, evalLast0 (∑ b : Fin n, liftLast (F0 a b) *
            ((if i.castSucc = a.castSucc then MvPolynomial.X b.castSucc else 0) -
             (if i.castSucc = b.castSucc then MvPolynomial.X a.castSucc else 0))) = C0 i := by
          rw [hF0_eq i]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_mul, evalLast0_liftLast, map_sub]
          congr 1
          congr 1
          · by_cases hia : i = a
            · subst hia; simp [evalLast0_X_castSucc]
            · have hne : i.castSucc ≠ a.castSucc := fun h => hia (Fin.castSucc_injective n h)
              simp [hia, hne]
          · by_cases hib : i = b
            · subst hib; simp [evalLast0_X_castSucc]
            · have hne : i.castSucc ≠ b.castSucc := fun h => hib (Fin.castSucc_injective n h)
              simp [hib, hne]
        rw [hsum, sub_self]
      let Q : Fin n → MvPolynomial (Fin (n + 1)) K := fun i => divLast (R i.castSucc)
      have hQ_hom : ∀ i : Fin n, (Q i).IsHomogeneous d := fun i => divLast_isHomogeneous (hR_hom i.castSucc)
      have hQ_eq : ∀ i : Fin n, R i.castSucc = MvPolynomial.X last * Q i := by
        intro i
        have h := eq_lift_evalLast0_add_X_mul_divLast (R i.castSucc)
        rw [hR_eval0 i, map_zero, zero_add] at h
        exact h
      have hR_last : R last = -∑ i : Fin n, MvPolynomial.X i.castSucc * Q i := by
        have hmul0 : MvPolynomial.X last * (R last + ∑ i : Fin n, MvPolynomial.X i.castSucc * Q i) = 0 := by
          rw [mul_add, Finset.mul_sum]
          have h1 : ∑ i : Fin n, MvPolynomial.X last * (MvPolynomial.X i.castSucc * Q i) =
              ∑ i : Fin n, MvPolynomial.X i.castSucc * R i.castSucc := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQ_eq i]; ring
          rw [h1, add_comm (MvPolynomial.X last * R last)]
          simpa [Fin.sum_univ_castSucc, last] using hR_rel
        have hsum0 : R last + ∑ i : Fin n, MvPolynomial.X i.castSucc * Q i = 0 :=
          X_mul_eq_zero_iff last _ hmul0
        exact eq_neg_of_add_eq_zero_left hsum0
      let F : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := fun u w =>
        if hu : u = last then 0
        else if hw : w = last then Q (u.castPred hu)
        else liftLast (F0 (u.castPred hu) (w.castPred hw))
      refine ⟨F, ?_, ?_⟩
      · intro u w
        dsimp only [F]
        split_ifs
        · exact MvPolynomial.isHomogeneous_zero _ _ d
        · exact hQ_hom _
        · exact liftLast_isHomogeneous (hF0_hom _ _)
      · intro k
        have hF_sum : ∑ u : Fin (n + 1), ∑ w : Fin (n + 1),
            F u w * ((if k = u then MvPolynomial.X w else 0) - (if k = w then MvPolynomial.X u else 0)) =
            (∑ a : Fin n, ∑ b : Fin n,
              liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) +
            ∑ a : Fin n, Q a *
              ((if k = a.castSucc then MvPolynomial.X last else 0) -
               (if k = last then MvPolynomial.X a.castSucc else 0)) := by
          rw [Fin.sum_univ_castSucc]
          have hlast_u : ∑ w : Fin (n + 1), F last w *
              ((if k = last then MvPolynomial.X w else 0) - (if k = w then MvPolynomial.X last else 0)) = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            simp [F]
          rw [hlast_u, add_zero]
          have hsplit : ∀ a : Fin n,
              ∑ w : Fin (n + 1), F a.castSucc w *
                ((if k = a.castSucc then MvPolynomial.X w else 0) -
                 (if k = w then MvPolynomial.X a.castSucc else 0)) =
              (∑ b : Fin n, liftLast (F0 a b) *
                ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
                 (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) +
              Q a * ((if k = a.castSucc then MvPolynomial.X last else 0) -
                (if k = last then MvPolynomial.X a.castSucc else 0)) := by
            intro a
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun b _ => ?_
              have ha : a.castSucc ≠ last := Fin.castSucc_ne_last a
              have hb : b.castSucc ≠ last := Fin.castSucc_ne_last b
              simp [F, ha, hb]
            · have ha : a.castSucc ≠ last := Fin.castSucc_ne_last a
              simp [F, ha, last]
          simp_rw [hsplit, Finset.sum_add_distrib]
        rw [hF_sum]
        have hC_eq : C k = (∑ a : Fin n, ∑ b : Fin n,
            liftLast (F0 a b) *
              ((if k = a.castSucc then MvPolynomial.X b.castSucc else 0) -
               (if k = b.castSucc then MvPolynomial.X a.castSucc else 0))) + R k := by
          dsimp only [R]; abel
        rw [hC_eq]
        congr 1
        by_cases hk : k = last
        · subst hk
          rw [hR_last]
          have hsum_last : ∑ a : Fin n, Q a *
              ((if last = a.castSucc then MvPolynomial.X last else (0 : MvPolynomial (Fin (n + 1)) K)) -
               (if last = last then MvPolynomial.X a.castSucc else 0)) =
              -∑ a : Fin n, MvPolynomial.X a.castSucc * Q a := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hne : last ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
            simp [hne, mul_comm]
          exact hsum_last.symm
        · let i : Fin n := k.castPred hk
          have hki : k = i.castSucc := (Fin.castSucc_castPred k hk).symm
          rw [hki, hQ_eq i]
          symm
          rw [Finset.sum_eq_single i]
          · have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [hne, mul_comm]
          · intro a _ ha
            have hne1 : i.castSucc ≠ a.castSucc := fun h => ha (Fin.castSucc_injective n h).symm
            have hne2 : i.castSucc ≠ last := Fin.castSucc_ne_last i
            simp [hne1, hne2]
          · intro h; exact absurd (Finset.mem_univ i) h

end PolySyzygy

/-! ### Section 3: Conjugation by `id + mulALin f ∘ₗ iota i ∘ₗ iota j` -/

section IotaIotaConj

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Unipotent operator `id + f ι_i ι_j` on `ExtMod R m n`. -/
def iotaIotaOp (f : SqZeroAlg R m) (i j : Fin n) : ExtMod R m n →ₗ[R] ExtMod R m n :=
  LinearMap.id + ExtMod.mulALin f ∘ₗ ExtMod.iota i ∘ₗ ExtMod.iota j

private lemma iotaIotaOp_apply (f : SqZeroAlg R m) (i j : Fin n) (x : ExtMod R m n) :
    iotaIotaOp f i j x = x + ExtMod.mulA f (ExtMod.iota i (ExtMod.iota j x)) := rfl

private lemma iota_iota_comm_iota (i j k : Fin n) (x : ExtMod R m n) :
    ExtMod.iota i (ExtMod.iota j (ExtMod.iota k x)) =
      ExtMod.iota k (ExtMod.iota i (ExtMod.iota j x)) := by
  have h1 : ExtMod.iota j (ExtMod.iota k x) = -ExtMod.iota k (ExtMod.iota j x) :=
    eq_neg_of_add_eq_zero_left (ExtMod.iota_anticomm j k x)
  have h2 : ExtMod.iota i (ExtMod.iota k (ExtMod.iota j x)) =
      -ExtMod.iota k (ExtMod.iota i (ExtMod.iota j x)) :=
    eq_neg_of_add_eq_zero_left (ExtMod.iota_anticomm i k (ExtMod.iota j x))
  rw [h1, map_neg, h2, neg_neg]

private lemma iota_iota_sq (i j : Fin n) (x : ExtMod R m n) :
    ExtMod.iota i (ExtMod.iota j (ExtMod.iota i (ExtMod.iota j x))) = 0 := by
  rw [iota_iota_comm_iota i j i, ExtMod.iota_self]

private lemma iotaIotaOp_comp_neg (f : SqZeroAlg R m) (i j : Fin n) (x : ExtMod R m n) :
    iotaIotaOp f i j (iotaIotaOp (-f) i j x) = x := by
  have hneg : ∀ y : ExtMod R m n, ExtMod.mulA (-f) y = -ExtMod.mulA f y := fun y => by
    have := ExtMod.mulA_add_left f (-f) y
    rw [add_neg_cancel, ExtMod.mulA_zero_left] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  simp only [iotaIotaOp_apply, map_add, ExtMod.iota_mulA, hneg, map_neg, iota_iota_sq,
    ExtMod.mulA_zero_right, add_zero, add_neg_cancel_right]

/-- Invertible equivalence `id + f ι_i ι_j` on `ExtMod R m n`. -/
def iotaIotaEquiv (f : SqZeroAlg R m) (i j : Fin n) : ExtMod R m n ≃ₗ[R] ExtMod R m n :=
  LinearEquiv.ofLinearMap (iotaIotaOp f i j) (iotaIotaOp (-f) i j)
    (LinearMap.ext fun x => iotaIotaOp_comp_neg f i j x)
    (LinearMap.ext fun x => by simpa using iotaIotaOp_comp_neg (-f) i j x)

private lemma iotaIotaOp_isWeight {p : ℕ} (hp2 : 2 ≤ p) {h : ℤ} {f : SqZeroAlg R m}
    (hf : f.IsHomog (p - 2)) (i j : Fin n) {x : ExtMod R m n} (hx : ExtMod.IsWeight p h x) :
    ExtMod.IsWeight p h (iotaIotaOp f i j x) := by
  rw [iotaIotaOp_apply]
  refine hx.add ?_
  have h1 := ((hx.iota j).iota i).mulA hf
  have heq : h - ((p : ℤ) - 2) - ((p : ℤ) - 2) + 2 * ((p - 2 : ℕ) : ℤ) = h := by
    rw [Nat.cast_sub hp2]; push_cast; ring
  rwa [heq] at h1

private lemma iotaIotaOp_conj_genDiff (f : SqZeroAlg R m) (i j : Fin n)
    (a b : Fin n → SqZeroAlg R m) (x : ExtMod R m n) :
    iotaIotaOp f i j (genDiff a b (iotaIotaOp (-f) i j x)) =
      genDiff a (fun k => b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) x := by
  have hnegA : ∀ (g : SqZeroAlg R m) (y : ExtMod R m n), ExtMod.mulA (-g) y = -ExtMod.mulA g y :=
    fun g y => by
      have := ExtMod.mulA_add_left g (-g) y
      rw [add_neg_cancel, ExtMod.mulA_zero_left] at this
      exact eq_neg_of_add_eq_zero_right this.symm
  have hnegR : ∀ (g : SqZeroAlg R m) (y : ExtMod R m n), ExtMod.mulA g (-y) = -ExtMod.mulA g y :=
    fun g y => by
      have := ExtMod.mulA_add_right g y (-y)
      rw [add_neg_cancel, ExtMod.mulA_zero_right] at this
      exact eq_neg_of_add_eq_zero_right this.symm
  have hiota_fix : ∀ k : Fin n,
      iotaIotaOp f i j (ExtMod.mulA (b k) (ExtMod.iota k (iotaIotaOp (-f) i j x))) =
        ExtMod.mulA (b k) (ExtMod.iota k x) := by
    intro k
    have hcomm : ∀ y : ExtMod R m n,
        iotaIotaOp f i j (ExtMod.mulA (b k) (ExtMod.iota k y)) =
        ExtMod.mulA (b k) (ExtMod.iota k (iotaIotaOp f i j y)) := by
      intro y
      simp only [iotaIotaOp_apply, map_add, ExtMod.iota_mulA, ExtMod.mulA_add_right,
        ← ExtMod.mulA_mul, mul_comm f (b k), iota_iota_comm_iota]
    rw [hcomm, iotaIotaOp_comp_neg]
  have heps_conj : ∀ k : Fin n,
      iotaIotaOp f i j (ExtMod.mulA (a k) (ExtMod.eps k (iotaIotaOp (-f) i j x))) =
        ExtMod.mulA (a k) (ExtMod.eps k x) +
        ((if j = k then ExtMod.mulA (f * a k) (ExtMod.iota i x) else 0) -
         (if i = k then ExtMod.mulA (f * a k) (ExtMod.iota j x) else 0)) := by
    intro k
    have hquad : ExtMod.iota i (ExtMod.iota j (ExtMod.eps k (ExtMod.iota i (ExtMod.iota j x)))) = 0 := by
      have h1 := ExtMod.comm_iota_iota_eps i j k (ExtMod.iota i (ExtMod.iota j x))
      rw [iota_iota_sq, map_zero, sub_zero] at h1
      rw [h1]
      have hi0 : ExtMod.iota i (ExtMod.iota i (ExtMod.iota j x)) = 0 := ExtMod.iota_self i _
      have hj0 : ExtMod.iota j (ExtMod.iota i (ExtMod.iota j x)) = 0 := by
        rw [← iota_iota_comm_iota i j j, ExtMod.iota_self, map_zero]
      split_ifs <;> simp [hi0, hj0]
    simp only [iotaIotaOp_apply, map_add, ExtMod.eps_mulA, ExtMod.iota_mulA, hnegA, map_neg,
      hnegR, ExtMod.mulA_add_right, ← ExtMod.mulA_mul, hquad, ExtMod.mulA_zero_right, add_zero]
    have hcomm_eq :
        ExtMod.mulA (a k) (ExtMod.eps k x) +
        ExtMod.mulA (f * a k) (ExtMod.iota i (ExtMod.iota j (ExtMod.eps k x))) +
        -(ExtMod.mulA (a k * f) (ExtMod.eps k (ExtMod.iota i (ExtMod.iota j x)))) =
        ExtMod.mulA (a k) (ExtMod.eps k x) +
        ExtMod.mulA (f * a k) (ExtMod.iota i (ExtMod.iota j (ExtMod.eps k x)) -
          ExtMod.eps k (ExtMod.iota i (ExtMod.iota j x))) := by
      rw [mul_comm (a k) f, sub_eq_add_neg, ExtMod.mulA_add_right, hnegR]; abel
    rw [hcomm_eq, ExtMod.comm_iota_iota_eps, sub_eq_add_neg, ExtMod.mulA_add_right, hnegR, ← sub_eq_add_neg]
    congr 1
    congr 1
    · split_ifs <;> simp [ExtMod.mulA_zero_right]
    · split_ifs <;> simp [ExtMod.mulA_zero_right]
  rw [genDiff_apply, genDiff_apply, map_sum]
  have hL : ∑ k : Fin n, iotaIotaOp f i j (ExtMod.mulA (a k) (ExtMod.eps k (iotaIotaOp (-f) i j x)) +
      ExtMod.mulA (b k) (ExtMod.iota k (iotaIotaOp (-f) i j x))) =
      (∑ k : Fin n, (ExtMod.mulA (a k) (ExtMod.eps k x) + ExtMod.mulA (b k) (ExtMod.iota k x))) +
      (ExtMod.mulA (f * a j) (ExtMod.iota i x) - ExtMod.mulA (f * a i) (ExtMod.iota j x)) := by
    have hterm : ∀ k : Fin n,
        iotaIotaOp f i j (ExtMod.mulA (a k) (ExtMod.eps k (iotaIotaOp (-f) i j x)) +
          ExtMod.mulA (b k) (ExtMod.iota k (iotaIotaOp (-f) i j x))) =
        (ExtMod.mulA (a k) (ExtMod.eps k x) + ExtMod.mulA (b k) (ExtMod.iota k x)) +
        ((if j = k then ExtMod.mulA (f * a k) (ExtMod.iota i x) else 0) -
         (if i = k then ExtMod.mulA (f * a k) (ExtMod.iota j x) else 0)) := by
      intro k
      rw [map_add, heps_conj k, hiota_fix k]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hR : ∑ k : Fin n, (ExtMod.mulA (a k) (ExtMod.eps k x) +
      ExtMod.mulA (b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) (ExtMod.iota k x)) =
      (∑ k : Fin n, (ExtMod.mulA (a k) (ExtMod.eps k x) + ExtMod.mulA (b k) (ExtMod.iota k x))) +
      (ExtMod.mulA (f * a j) (ExtMod.iota i x) - ExtMod.mulA (f * a i) (ExtMod.iota j x)) := by
    have hterm : ∀ k : Fin n,
        ExtMod.mulA (a k) (ExtMod.eps k x) +
          ExtMod.mulA (b k + f * ((if k = i then a j else 0) - (if k = j then a i else 0))) (ExtMod.iota k x) =
        (ExtMod.mulA (a k) (ExtMod.eps k x) + ExtMod.mulA (b k) (ExtMod.iota k x)) +
        ((if k = i then ExtMod.mulA (f * a j) (ExtMod.iota i x) else 0) -
         (if k = j then ExtMod.mulA (f * a i) (ExtMod.iota j x) else 0)) := by
      intro k
      rw [mul_sub, ExtMod.mulA_add_left, sub_eq_add_neg, ExtMod.mulA_add_left, hnegA, ← sub_eq_add_neg]
      have h1 : ExtMod.mulA (f * if k = i then a j else 0) (ExtMod.iota k x) =
          if k = i then ExtMod.mulA (f * a j) (ExtMod.iota i x) else 0 := by
        split_ifs with hki
        · subst hki; rfl
        · rw [mul_zero, ExtMod.mulA_zero_left]
      have h2 : ExtMod.mulA (f * if k = j then a i else 0) (ExtMod.iota k x) =
          if k = j then ExtMod.mulA (f * a i) (ExtMod.iota j x) else 0 := by
        split_ifs with hkj
        · subst hkj; rfl
        · rw [mul_zero, ExtMod.mulA_zero_left]
      rw [h1, h2]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hL, hR]

/-- Compose `iotaIotaEquiv` over a list of index pairs, accumulating additive shifts on `b`. -/
private lemma exists_iotaIota_list_conj {p : ℕ} (hp2 : 2 ≤ p)
    (a b : Fin n → SqZeroAlg R m) (f : Fin n → Fin n → SqZeroAlg R m)
    (hf : ∀ i j, (f i j).IsHomog (p - 2)) :
    ∀ (L : List (Fin n × Fin n)),
      ∃ (e : ExtMod R m n ≃ₗ[R] ExtMod R m n),
        (∀ h x, ExtMod.IsWeight p h x → ExtMod.IsWeight p h (e x)) ∧
        (∀ h y, ExtMod.IsWeight p h y → ExtMod.IsWeight p h (e.symm y)) ∧
        (∀ x, e (genDiff a b (e.symm x)) =
          genDiff a (fun k => b k + (L.map fun q =>
            f q.1 q.2 * ((if k = q.1 then a q.2 else 0) - (if k = q.2 then a q.1 else 0))).sum) x)
  | [] => ⟨LinearEquiv.refl R _, fun _ _ hx => hx, fun _ _ hy => hy, fun x => by simp⟩
  | q :: L => by
      obtain ⟨eL, hLwt, hLinv, hLconj⟩ := exists_iotaIota_list_conj hp2 a b f hf L
      let eq := iotaIotaEquiv (f q.1 q.2) q.1 q.2
      refine ⟨eL.trans eq,
        fun h x hx => iotaIotaOp_isWeight hp2 (hf q.1 q.2) q.1 q.2 (hLwt h x hx),
        fun h y hy => hLinv h _ (iotaIotaOp_isWeight hp2 (hf q.1 q.2).neg q.1 q.2 hy),
        fun x => ?_⟩
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
      rw [hLconj]
      change iotaIotaOp (f q.1 q.2) q.1 q.2 (genDiff a _ (iotaIotaOp (-f q.1 q.2) q.1 q.2 x)) = _
      rw [iotaIotaOp_conj_genDiff]
      have harg : (fun k => b k + (L.map fun q' =>
            f q'.1 q'.2 * ((if k = q'.1 then a q'.2 else 0) - (if k = q'.2 then a q'.1 else 0))).sum +
            f q.1 q.2 * ((if k = q.1 then a q.2 else 0) - (if k = q.2 then a q.1 else 0))) =
          (fun k => b k + ((q :: L).map fun q' =>
            f q'.1 q'.2 * ((if k = q'.1 then a q'.2 else 0) - (if k = q'.2 then a q'.1 else 0))).sum) := by
        ext k S
        simp only [List.map_cons, List.sum_cons, SqZeroAlg.add_coeff]
        ring
      rw [harg]

end IotaIotaConj

/-! ### Section 4: Finite-dimensional graded complexes and Künneth homotopy -/

section Kunneth

/-- Parity sign `(-1)^b` for `b : Bool`. -/
private def bSign {K : Type*} [Ring K] (b : Bool) : K :=
  if b then -1 else 1

private lemma bSign_mul_self {K : Type*} [Ring K] (b : Bool) : (bSign b : K) * bSign b = 1 := by
  cases b <;> simp [bSign]

/-- A finite-dimensional graded cochain complex on `ι → K` with weight shift `+p` and parity flip. -/
private structure GradedComp (K : Type*) [Field K] (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  wt : ι → ℤ
  par : ι → Bool
  d : (ι → K) →ₗ[K] (ι → K)
  d_sq : ∀ x, d (d x) = 0
  d_shift : ∀ (h : ℤ) (b : Bool) (x : ι → K),
    (∀ i, wt i ≠ h ∨ par i ≠ b → x i = 0) →
    (∀ i, wt i ≠ h + (p : ℤ) ∨ par i ≠ !b → d x i = 0)

namespace GradedComp

variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight-`h` vanishing predicate on `GradedComp`. -/
def Vanishes (C : GradedComp K p ι) (h : ℤ) : Prop :=
  ∀ x : ι → K,
    (∀ i, C.wt i ≠ h → x i = 0) →
    C.d x = 0 →
    ∃ y : ι → K, (∀ i, C.wt i ≠ h - (p : ℤ) → y i = 0) ∧ C.d y = x

/-- Homogeneous `(h, b)`-subspace of `ι → K`. -/
def VSub (C : GradedComp K p ι) (h : ℤ) (b : Bool) : Submodule K (ι → K) where
  carrier := {x | ∀ i, C.wt i ≠ h ∨ C.par i ≠ b → x i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

/-- Projection onto `VSub C h b`. -/
def projHB (C : GradedComp K p ι) (h : ℤ) (b : Bool) : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := if C.wt i = h ∧ C.par i = b then x i else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma projHB_mem (C : GradedComp K p ι) (h : ℤ) (b : Bool) (x : ι → K) :
    C.projHB h b x ∈ C.VSub h b := by
  intro i hi
  change (if C.wt i = h ∧ C.par i = b then x i else 0) = 0
  have hnot : ¬(C.wt i = h ∧ C.par i = b) := by rcases hi with h1 | h2 <;> tauto
  rw [ite_eq_right hnot]

private lemma projHB_eq_self (C : GradedComp K p ι) {h : ℤ} {b : Bool} {x : ι → K}
    (hx : x ∈ C.VSub h b) : C.projHB h b x = x := by
  ext i
  change (if C.wt i = h ∧ C.par i = b then x i else 0) = x i
  by_cases hc : C.wt i = h ∧ C.par i = b
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    have hor : C.wt i ≠ h ∨ C.par i ≠ b := by
      by_cases h1 : C.wt i = h
      · exact Or.inr fun h2 => hc ⟨h1, h2⟩
      · exact Or.inl h1
    exact (hx i hor).symm

private lemma projHB_eq_zero_of_ne (C : GradedComp K p ι) {h h' : ℤ} {b b' : Bool}
    (hne : (h, b) ≠ (h', b')) {x : ι → K} (hx : x ∈ C.VSub h b) :
    C.projHB h' b' x = 0 := by
  ext i
  change (if C.wt i = h' ∧ C.par i = b' then x i else 0) = 0
  split_ifs with hc
  · apply hx i
    by_contra hor
    push Not at hor
    exact hne (Prod.ext (hor.1.symm.trans hc.1) (hor.2.symm.trans hc.2))
  · rfl

/-- Existence of a graded chain homotopy `(s, π)` on any finite-dimensional `GradedComp` over a field. -/
lemma exists_homotopy_retract (C : GradedComp K p ι) :
    ∃ (s π : (ι → K) →ₗ[K] (ι → K)),
      (∀ x, C.d (s x) + s (C.d x) = x - π x) ∧
      (∀ x, C.d (π x) = 0) ∧
      (∀ x, π (C.d x) = 0) ∧
      (∀ h b x, x ∈ C.VSub h b → π x ∈ C.VSub h b) ∧
      (∀ h b x, x ∈ C.VSub h b → s x ∈ C.VSub (h - (p : ℤ)) (!b)) ∧
      (∀ h, C.Vanishes h → ∀ b x, x ∈ C.VSub h b → π x = 0) := by
  let Z : ℤ → Bool → Submodule K (ι → K) := fun h b => C.VSub h b ⊓ LinearMap.ker C.d
  let B : ℤ → Bool → Submodule K (ι → K) := fun h b => Submodule.map C.d (C.VSub (h - (p : ℤ)) (!b))
  have hBZ : ∀ h b, B h b ≤ Z h b := by
    rintro h b _ ⟨y, hy, rfl⟩
    refine ⟨?_, C.d_sq y⟩
    have h1 := C.d_shift (h - (p : ℤ)) (!b) y hy
    have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
    have heq2 : (!(!b)) = b := Bool.not_not b
    intro i hi
    apply h1 i
    rwa [heq1, heq2]
  have hex_H : ∀ h b, ∃ H0 : Submodule K (Z h b),
      IsCompl ((B h b).comap (Z h b).subtype) H0 :=
    fun h b => Submodule.exists_isCompl _
  let H0 : ∀ h b, Submodule K (Z h b) := fun h b => Classical.choose (hex_H h b)
  have hH0 : ∀ h b, IsCompl ((B h b).comap (Z h b).subtype) (H0 h b) :=
    fun h b => Classical.choose_spec (hex_H h b)
  have hex_C : ∀ h b, ∃ C0 : Submodule K (C.VSub h b),
      IsCompl ((Z h b).comap (C.VSub h b).subtype) C0 :=
    fun h b => Submodule.exists_isCompl _
  let C0 : ∀ h b, Submodule K (C.VSub h b) := fun h b => Classical.choose (hex_C h b)
  have hC0 : ∀ h b, IsCompl ((Z h b).comap (C.VSub h b).subtype) (C0 h b) :=
    fun h b => Classical.choose_spec (hex_C h b)
  let Csub : ℤ → Bool → Submodule K (ι → K) := fun h b => Submodule.map (C.VSub h b).subtype (C0 h b)
  have hd_Csub_mem : ∀ h b (c : Csub (h - (p : ℤ)) (!b)), C.d c.1 ∈ B h b := by
    rintro h b ⟨_, ⟨u, _, rfl⟩⟩
    exact ⟨u.1, u.2, rfl⟩
  let dRes : ∀ h b, Csub (h - (p : ℤ)) (!b) →ₗ[K] B h b := fun h b =>
    { toFun := fun c => ⟨C.d c.1, hd_Csub_mem h b c⟩
      map_add' := fun x y => Subtype.ext (map_add C.d x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul C.d r x.1) }
  have hdRes_inj : ∀ h b, Function.Injective (dRes h b) := by
    intro h b ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hd0 : C.d (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
    have hsubC : x - y ∈ Csub (h - (p : ℤ)) (!b) := (Csub (h - (p : ℤ)) (!b)).sub_mem hx hy
    rcases hsubC with ⟨u, huC, hu_eq⟩
    have huZ : u ∈ (Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype :=
      ⟨u.2, by simpa [hu_eq] using hd0⟩
    have hu0 : u = 0 := by
      have hmem : u ∈ (Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype ⊓
          C0 (h - (p : ℤ)) (!b) := ⟨huZ, huC⟩
      rw [(hC0 (h - (p : ℤ)) (!b)).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hxy0 : x - y = 0 := by rw [← hu_eq, hu0]; rfl
    exact Subtype.ext (sub_eq_zero.mp hxy0)
  have hdRes_surj : ∀ h b, Function.Surjective (dRes h b) := by
    intro h b ⟨z, ⟨y, hyV, hy_eq⟩⟩
    let yv : C.VSub (h - (p : ℤ)) (!b) := ⟨y, hyV⟩
    let yZ := ((Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype).projection
      (C0 (h - (p : ℤ)) (!b)) (hC0 (h - (p : ℤ)) (!b)) yv
    let yC := (C0 (h - (p : ℤ)) (!b)).projection
      ((Z (h - (p : ℤ)) (!b)).comap (C.VSub (h - (p : ℤ)) (!b)).subtype)
      (hC0 (h - (p : ℤ)) (!b)).symm yv
    have hsum : yZ + yC = yv :=
      Submodule.projection_add_projection_eq_self (hC0 (h - (p : ℤ)) (!b)) yv
    have hyZ_ker : C.d yZ.1 = 0 := by
      have hmem := Submodule.projection_apply_mem (hC0 (h - (p : ℤ)) (!b)) yv
      exact hmem.2
    have hyC_mem : yC.1 ∈ Csub (h - (p : ℤ)) (!b) :=
      ⟨yC, Submodule.projection_apply_mem (hC0 (h - (p : ℤ)) (!b)).symm yv, rfl⟩
    refine ⟨⟨yC.1, hyC_mem⟩, Subtype.ext ?_⟩
    have hy_split : yZ.1 + yC.1 = y := congrArg Subtype.val hsum
    have := congrArg C.d hy_split
    rw [map_add, hyZ_ker, zero_add] at this
    exact this.trans hy_eq
  let dEquiv : ∀ h b, Csub (h - (p : ℤ)) (!b) ≃ₗ[K] B h b :=
    fun h b => LinearEquiv.ofBijective (dRes h b) ⟨hdRes_inj h b, hdRes_surj h b⟩
  let pV : ∀ h b, (ι → K) →ₗ[K] C.VSub h b := fun h b =>
    { toFun := fun x => ⟨C.projHB h b x, C.projHB_mem h b x⟩
      map_add' := fun x y => Subtype.ext (map_add (C.projHB h b) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (C.projHB h b) r x) }
  let toZ : ∀ h b, ((Z h b).comap (C.VSub h b).subtype) →ₗ[K] Z h b := fun h b =>
    { toFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toB : ∀ h b, ((B h b).comap (Z h b).subtype) →ₗ[K] B h b := fun h b =>
    { toFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projZ : ∀ h b, C.VSub h b →ₗ[K] Z h b := fun h b =>
    (toZ h b) ∘ₗ ((Z h b).comap (C.VSub h b).subtype).projectionOnto (C0 h b) (hC0 h b)
  let projH_val : ∀ h b, Z h b →ₗ[K] (ι → K) := fun h b =>
    (Z h b).subtype ∘ₗ (H0 h b).subtype ∘ₗ
      (H0 h b).projectionOnto ((B h b).comap (Z h b).subtype) (hH0 h b).symm
  let projB_val : ∀ h b, Z h b →ₗ[K] B h b := fun h b =>
    (toB h b) ∘ₗ ((B h b).comap (Z h b).subtype).projectionOnto (H0 h b) (hH0 h b)
  let π_hb : ∀ h b, (ι → K) →ₗ[K] (ι → K) := fun h b =>
    (projH_val h b) ∘ₗ (projZ h b) ∘ₗ (pV h b)
  let s_hb : ∀ h b, (ι → K) →ₗ[K] (ι → K) := fun h b =>
    (Csub (h - (p : ℤ)) (!b)).subtype ∘ₗ (dEquiv h b).symm.toLinearMap ∘ₗ
      (projB_val h b) ∘ₗ (projZ h b) ∘ₗ (pV h b)
  let Shb : Finset (ℤ × Bool) := Finset.univ.image (fun i : ι => (C.wt i, C.par i))
  let π : (ι → K) →ₗ[K] (ι → K) := ∑ hb ∈ Shb, π_hb hb.1 hb.2
  let s : (ι → K) →ₗ[K] (ι → K) := ∑ hb ∈ Shb, s_hb hb.1 hb.2
  have hπ_hb_mem : ∀ h b x, π_hb h b x ∈ C.VSub h b := fun h b x =>
    ((H0 h b).projectionOnto _ (hH0 h b).symm (projZ h b (pV h b x))).1.2.1
  have hπ_hb_ker : ∀ h b x, C.d (π_hb h b x) = 0 := fun h b x =>
    ((H0 h b).projectionOnto _ (hH0 h b).symm (projZ h b (pV h b x))).1.2.2
  have hs_hb_Csub : ∀ h b x, s_hb h b x ∈ Csub (h - (p : ℤ)) (!b) :=
    fun h b x => ((dEquiv h b).symm (projB_val h b (projZ h b (pV h b x)))).2
  have hs_hb_VSub : ∀ h b x, s_hb h b x ∈ C.VSub (h - (p : ℤ)) (!b) := fun h b x => by
    rcases hs_hb_Csub h b x with ⟨u, _, hu⟩
    exact hu ▸ u.2
  have hπ_hb_zero_of_ne : ∀ {h h' : ℤ} {b b' : Bool} (hne : (h, b) ≠ (h', b'))
      {x : ι → K}, x ∈ C.VSub h b → π_hb h' b' x = 0 := by
    intro h h' b b' hne x hx
    have hp0 : pV h' b' x = 0 := Subtype.ext (C.projHB_eq_zero_of_ne hne hx)
    simp [π_hb, hp0]
  have hs_hb_zero_of_ne : ∀ {h h' : ℤ} {b b' : Bool} (hne : (h, b) ≠ (h', b'))
      {x : ι → K}, x ∈ C.VSub h b → s_hb h' b' x = 0 := by
    intro h h' b b' hne x hx
    have hp0 : pV h' b' x = 0 := Subtype.ext (C.projHB_eq_zero_of_ne hne hx)
    simp [s_hb, hp0]
  have hmem_Shb : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → x ≠ 0 → (h, b) ∈ Shb := by
    intro h b x hx hxne
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hxne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hwt : C.wt i = h := by
      by_contra hne; exact hi (hx i (Or.inl hne))
    have hpar : C.par i = b := by
      by_contra hne; exact hi (hx i (Or.inr hne))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext hwt hpar⟩
  have hπ_apply_V : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → π x = π_hb h b x := by
    intro h b x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmem := hmem_Shb hx hx0
      rw [LinearMap.sum_apply, Finset.sum_eq_single (h, b)]
      · intro hb _ hne; exact hπ_hb_zero_of_ne hne.symm hx
      · intro hnot; exact absurd hmem hnot
  have hs_apply_V : ∀ {h : ℤ} {b : Bool} {x : ι → K}, x ∈ C.VSub h b → s x = s_hb h b x := by
    intro h b x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmem := hmem_Shb hx hx0
      rw [LinearMap.sum_apply, Finset.sum_eq_single (h, b)]
      · intro hb _ hne; exact hs_hb_zero_of_ne hne.symm hx
      · intro hnot; exact absurd hmem hnot
  have hsum_proj : ∀ x : ι → K, ∑ hb ∈ Shb, C.projHB hb.1 hb.2 x = x := by
    intro x
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C.wt i, C.par i)]
    · change (if C.wt i = C.wt i ∧ C.par i = C.par i then x i else 0) = x i
      simp
    · intro hb _ hne
      change (if C.wt i = hb.1 ∧ C.par i = hb.2 then x i else 0) = 0
      have hnot : ¬(C.wt i = hb.1 ∧ C.par i = hb.2) := fun hc =>
        hne (Prod.ext hc.1.symm hc.2.symm)
      rw [ite_eq_right hnot]
    · intro hnot
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  have hhom_V : ∀ h b (x : ι → K), x ∈ C.VSub h b → C.d (s x) + s (C.d x) = x - π x := by
    intro h b x hx
    rw [hs_apply_V hx, hπ_apply_V hx]
    let xv : C.VSub h b := ⟨x, hx⟩
    have hpx : pV h b x = xv := Subtype.ext (C.projHB_eq_self hx)
    let xZ := projZ h b xv
    let xC_sub := (C0 h b).projectionOnto ((Z h b).comap (C.VSub h b).subtype) (hC0 h b).symm xv
    have hsplit1 : xZ.1 + xC_sub.1.1 = x := by
      have h1 := Submodule.projection_add_projection_eq_self (hC0 h b) xv
      exact congrArg Subtype.val h1
    let xB := projB_val h b xZ
    let xH := projH_val h b xZ
    have hsplit2 : xB.1 + xH = xZ.1 := by
      have h2 := Submodule.projection_add_projection_eq_self (hH0 h b) xZ
      exact congrArg Subtype.val h2
    have hπ_eq : π_hb h b x = xH := by simp [π_hb, hpx, xZ, xH]
    have hds_eq : C.d (s_hb h b x) = xB.1 := by
      have h1 : dRes h b ((dEquiv h b).symm xB) = xB := (dEquiv h b).apply_symm_apply xB
      have h2 := congrArg Subtype.val h1
      simpa [s_hb, hpx, xZ, xB, dRes] using h2
    have hsd_eq : s (C.d x) = xC_sub.1.1 := by
      have hdx_V : C.d x ∈ C.VSub (h + (p : ℤ)) (!b) := C.d_shift h b x hx
      rw [hs_apply_V hdx_V]
      have hdx_eq : C.d x = C.d xC_sub.1.1 := by
        rw [← hsplit1, map_add, xZ.2.2, zero_add]
      have hdx_B : C.d x ∈ B (h + (p : ℤ)) (!b) := by
        refine ⟨x, ?_, rfl⟩
        have heq1 : h + (p : ℤ) - (p : ℤ) = h := add_sub_cancel_right h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        rw [heq1, heq2]; exact hx
      have hdx_Z : C.d x ∈ Z (h + (p : ℤ)) (!b) := hBZ (h + (p : ℤ)) (!b) hdx_B
      let y := s_hb (h + (p : ℤ)) (!b) (C.d x)
      have hy_Csub : y ∈ Csub h b := by
        have h1 := hs_hb_Csub (h + (p : ℤ)) (!b) (C.d x)
        have heq1 : h + (p : ℤ) - (p : ℤ) = h := add_sub_cancel_right h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        rw [heq1, heq2] at h1; exact h1
      have hdy_eq : C.d y = C.d x := by
        have hp_dx : pV (h + (p : ℤ)) (!b) (C.d x) = ⟨C.d x, hdx_V⟩ :=
          Subtype.ext (C.projHB_eq_self hdx_V)
        have hz_dx : projZ (h + (p : ℤ)) (!b) ⟨C.d x, hdx_V⟩ = ⟨C.d x, hdx_Z⟩ := by
          apply Subtype.ext
          change ((((Z (h + (p : ℤ)) (!b)).comap (C.VSub (h + (p : ℤ)) (!b)).subtype).projectionOnto
            (C0 (h + (p : ℤ)) (!b)) (hC0 (h + (p : ℤ)) (!b)) ⟨C.d x, hdx_V⟩).1 : ι → K) = C.d x
          rw [Submodule.projectionOnto_apply_of_mem_left (hC0 (h + (p : ℤ)) (!b)) hdx_Z]
        have hb_dx : projB_val (h + (p : ℤ)) (!b) ⟨C.d x, hdx_Z⟩ = ⟨C.d x, hdx_B⟩ := by
          apply Subtype.ext
          change ((((B (h + (p : ℤ)) (!b)).comap (Z (h + (p : ℤ)) (!b)).subtype).projectionOnto
            (H0 (h + (p : ℤ)) (!b)) (hH0 (h + (p : ℤ)) (!b)) ⟨C.d x, hdx_Z⟩).1 : ι → K) = C.d x
          rw [Submodule.projectionOnto_apply_of_mem_left (hH0 (h + (p : ℤ)) (!b)) hdx_B]
        have h1 : dRes (h + (p : ℤ)) (!b) ((dEquiv (h + (p : ℤ)) (!b)).symm ⟨C.d x, hdx_B⟩) =
            ⟨C.d x, hdx_B⟩ := (dEquiv (h + (p : ℤ)) (!b)).apply_symm_apply _
        have h2 := congrArg Subtype.val h1
        simpa [y, s_hb, hp_dx, hz_dx, hb_dx, dRes] using h2
      have hdiff_C : y - xC_sub.1.1 ∈ Csub h b :=
        (Csub h b).sub_mem hy_Csub ⟨xC_sub.1, xC_sub.2, rfl⟩
      have hdiff_ker : C.d (y - xC_sub.1.1) = 0 := by
        rw [map_sub, hdy_eq, hdx_eq, sub_self]
      rcases hdiff_C with ⟨u, huC, hu_eq⟩
      have huZ : u ∈ (Z h b).comap (C.VSub h b).subtype := ⟨u.2, by simpa [hu_eq] using hdiff_ker⟩
      have hu0 : u = 0 := by
        have hmem : u ∈ (Z h b).comap (C.VSub h b).subtype ⊓ C0 h b := ⟨huZ, huC⟩
        rw [(hC0 h b).inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      have h0 : y - xC_sub.1.1 = 0 := by rw [← hu_eq, hu0]; rfl
      exact sub_eq_zero.mp h0
    rw [hπ_eq, hds_eq, hsd_eq, ← hsplit1, ← hsplit2]
    abel
  refine ⟨s, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    conv_lhs => rw [← hsum_proj x]
    conv_rhs => rw [← hsum_proj x]
    simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun hb _ => hhom_V hb.1 hb.2 _ (C.projHB_mem hb.1 hb.2 x)
  · intro x
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun hb _ => hπ_hb_ker hb.1 hb.2 x
  · intro x
    conv_lhs => rw [← hsum_proj x]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun hb _ => ?_
    have hV := C.projHB_mem hb.1 hb.2 x
    have hdxV := C.d_shift hb.1 hb.2 _ hV
    rw [hπ_apply_V hdxV]
    have hdxB : C.d (C.projHB hb.1 hb.2 x) ∈ B (hb.1 + (p : ℤ)) (!hb.2) := by
      refine ⟨C.projHB hb.1 hb.2 x, ?_, rfl⟩
      have heq1 : hb.1 + (p : ℤ) - (p : ℤ) = hb.1 := add_sub_cancel_right hb.1 (p : ℤ)
      have heq2 : (!(!hb.2)) = hb.2 := Bool.not_not hb.2
      rw [heq1, heq2]; exact hV
    have hdxZ : C.d (C.projHB hb.1 hb.2 x) ∈ Z (hb.1 + (p : ℤ)) (!hb.2) := hBZ _ _ hdxB
    have hp_dx : pV (hb.1 + (p : ℤ)) (!hb.2) (C.d (C.projHB hb.1 hb.2 x)) = ⟨_, hdxV⟩ :=
      Subtype.ext (C.projHB_eq_self hdxV)
    have hz_dx : projZ (hb.1 + (p : ℤ)) (!hb.2) ⟨_, hdxV⟩ = ⟨_, hdxZ⟩ := by
      apply Subtype.ext
      change ((((Z _ _).comap (C.VSub _ _).subtype).projectionOnto (C0 _ _) (hC0 _ _) ⟨_, hdxV⟩).1 : ι → K) = _
      rw [Submodule.projectionOnto_apply_of_mem_left (hC0 _ _) hdxZ]
    have hh_dx : (H0 (hb.1 + (p : ℤ)) (!hb.2)).projectionOnto
        ((B (hb.1 + (p : ℤ)) (!hb.2)).comap (Z (hb.1 + (p : ℤ)) (!hb.2)).subtype)
        (hH0 (hb.1 + (p : ℤ)) (!hb.2)).symm ⟨_, hdxZ⟩ = 0 :=
      Submodule.projectionOnto_apply_of_mem_right (hH0 _ _).symm hdxB
    simp [π_hb, projH_val, hp_dx, hz_dx, hh_dx]
  · intro h b x hx
    rw [hπ_apply_V hx]
    exact hπ_hb_mem h b x
  · intro h b x hx
    rw [hs_apply_V hx]
    exact hs_hb_VSub h b x
  · intro h hvan b x hx
    rw [hπ_apply_V hx]
    have hBZ_eq : (B h b).comap (Z h b).subtype = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_wt : ∀ i, C.wt i ≠ h → z.1 i = 0 := fun i hi => z.2.1 i (Or.inl hi)
      obtain ⟨y, hy_wt, hy_eq⟩ := hvan z.1 hz_wt z.2.2
      let y1 := C.projHB (h - (p : ℤ)) (!b) y
      let y2 := C.projHB (h - (p : ℤ)) b y
      have hy_sum : y = y1 + y2 := by
        ext i
        change y i = (if C.wt i = h - (p : ℤ) ∧ C.par i = !b then y i else 0) +
          (if C.wt i = h - (p : ℤ) ∧ C.par i = b then y i else 0)
        by_cases hwi : C.wt i = h - (p : ℤ)
        · cases hpi : C.par i <;> cases b <;> simp [hwi]
        · simp [hwi, hy_wt i hwi]
      have hdy1_V : C.d y1 ∈ C.VSub h b := by
        have h1 := C.d_shift (h - (p : ℤ)) (!b) y1 (C.projHB_mem _ _ y)
        have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
        have heq2 : (!(!b)) = b := Bool.not_not b
        intro i hi; apply h1 i; rwa [heq1, heq2]
      have hdy2_V : C.d y2 ∈ C.VSub h (!b) := by
        have h1 := C.d_shift (h - (p : ℤ)) b y2 (C.projHB_mem _ _ y)
        have heq1 : h - (p : ℤ) + (p : ℤ) = h := sub_add_cancel h (p : ℤ)
        intro i hi; apply h1 i; rwa [heq1]
      have hdy1_eq : C.d y1 = z.1 := by
        have h1 : C.d y1 + C.d y2 = z.1 := by rw [← map_add, ← hy_sum, hy_eq]
        have h2 := congrArg (C.projHB h b) h1
        have hne : (h, !b) ≠ (h, b) := by
          intro heq
          have hb := congrArg Prod.snd heq
          cases b <;> simp at hb
        rw [map_add, C.projHB_eq_self hdy1_V, C.projHB_eq_zero_of_ne hne hdy2_V,
            C.projHB_eq_self z.2.1, add_zero] at h2
        exact h2
      exact ⟨y1, C.projHB_mem _ _ y, hdy1_eq⟩
    have hH_bot : H0 h b = ⊥ := by
      have hinf := (hH0 h b).inf_eq_bot
      rw [hBZ_eq, top_inf_eq] at hinf
      exact hinf
    let u : Z h b := ((H0 h b).projectionOnto ((B h b).comap (Z h b).subtype) (hH0 h b).symm
        (projZ h b (pV h b x))).1
    have hu_mem : u ∈ H0 h b := Subtype.prop _
    rw [hH_bot, Submodule.mem_bot] at hu_mem
    change (u : ι → K) = 0
    rw [hu_mem]; rfl

end GradedComp

/-! ### Tensor product of two `GradedComp`s on `ι₁ × ι₂ → K` -/

section TensorComp

private def mapLeft {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (f : (ι₁ → K) →ₗ[K] (ι₁ → K)) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := f (fun i => x (i, q.2)) q.1
  map_add' x y := by ext ⟨i, j⟩; exact congrFun (map_add f _ _) i
  map_smul' r x := by ext ⟨i, j⟩; exact congrFun (map_smul f r _) i

private def mapRight {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (g : (ι₂ → K) →ₗ[K] (ι₂ → K)) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := g (fun j => x (q.1, j)) q.2
  map_add' x y := by ext ⟨i, j⟩; exact congrFun (map_add g _ _) j
  map_smul' r x := by ext ⟨i, j⟩; exact congrFun (map_smul g r _) j

private def signLeft {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) where
  toFun x q := (bSign (par₁ q.1) : K) * x q
  map_add' x y := by ext ⟨i, j⟩; simp [mul_add]
  map_smul' r x := by ext ⟨i, j⟩; simp [mul_left_comm]

private lemma mapLeft_comp {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (f₁ f₂ : (ι₁ → K) →ₗ[K] (ι₁ → K)) (x : ι₁ × ι₂ → K) :
    mapLeft f₁ (mapLeft f₂ x) = mapLeft (f₁ ∘ₗ f₂) x := rfl

private lemma mapRight_comp {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (g₁ g₂ : (ι₂ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ × ι₂ → K) :
    mapRight g₁ (mapRight g₂ x) = mapRight (g₁ ∘ₗ g₂) x := rfl

private lemma mapLeft_mapRight_comm {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (g : (ι₂ → K) →ₗ[K] (ι₂ → K)) (x : ι₁ × ι₂ → K) :
    mapLeft f (mapRight g x) = mapRight g (mapLeft f x) := by
  have hg : ∀ (y : ι₂ → K) (j : ι₂),
      g y j = ∑ j' : ι₂, y j' * g (fun k => if k = j' then 1 else 0) j := by
    intro y j
    have hy : y = ∑ j' : ι₂, y j' • (fun k : ι₂ => if k = j' then (1 : K) else 0) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => by simp
  ext ⟨i, j⟩
  change f (fun i' => g (fun j' => x (i', j')) j) i = g (fun j' => f (fun i' => x (i', j')) i) j
  rw [hg (fun j' => f (fun i' => x (i', j')) i) j]
  have hfun : (fun i' => g (fun j' => x (i', j')) j) =
      ∑ j' : ι₂, g (fun k => if k = j' then 1 else 0) j • (fun i' => x (i', j')) := by
    ext i'
    rw [hg (fun j' => x (i', j')) j, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => by simp [mul_comm]
  rw [hfun, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j' _ => by simp [mul_comm]

private lemma signLeft_sq {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) (x : ι₁ × ι₂ → K) :
    signLeft par₁ (signLeft par₁ x) = x := by
  ext ⟨i, j⟩
  change (bSign (par₁ i) : K) * ((bSign (par₁ i) : K) * x (i, j)) = x (i, j)
  rw [← mul_assoc, bSign_mul_self, one_mul]

private lemma signLeft_mapRight_comm {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    (par₁ : ι₁ → Bool) (g : (ι₂ → K) →ₗ[K] (ι₂ → K))
    (x : ι₁ × ι₂ → K) :
    signLeft par₁ (mapRight g x) = mapRight g (signLeft par₁ x) := by
  ext ⟨i, j⟩
  change (bSign (par₁ i) : K) * g (fun j' => x (i, j')) j =
    g (fun j' => (bSign (par₁ i) : K) * x (i, j')) j
  have h1 : (fun j' => (bSign (par₁ i) : K) * x (i, j')) = (bSign (par₁ i) : K) • (fun j' => x (i, j')) := rfl
  rw [h1, map_smul]; rfl

private lemma signLeft_mapLeft_anticomm {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : GradedComp K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ b (y : ι₁ → K), (∀ i, C₁.par i ≠ b → y i = 0) → (∀ i, C₁.par i ≠ !b → f y i = 0))
    (x : ι₁ × ι₂ → K) :
    signLeft C₁.par (mapLeft f x) = -mapLeft f (signLeft C₁.par x) := by
  ext ⟨i, j⟩
  let y : ι₁ → K := fun i' => x (i', j)
  let yf : ι₁ → K := fun i' => if C₁.par i' = false then y i' else 0
  let yt : ι₁ → K := fun i' => if C₁.par i' = true then y i' else 0
  have hy_split : y = yf + yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, h]
  have hsy : (fun i' => (bSign (C₁.par i') : K) * y i') = yf - yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, bSign, h]
  have hff : ∀ i', C₁.par i' ≠ false → yf i' = 0 := fun i' hi => by simp [yf, hi]
  have hft : ∀ i', C₁.par i' ≠ true → yt i' = 0 := fun i' hi => by simp [yt, hi]
  have hfyf : ∀ i', C₁.par i' ≠ true → f yf i' = 0 := fun i' hi => hf false yf hff i' hi
  have hfyt : ∀ i', C₁.par i' ≠ false → f yt i' = 0 := fun i' hi => hf true yt hft i' hi
  change (bSign (C₁.par i) : K) * f y i = -f (fun i' => (bSign (C₁.par i') : K) * y i') i
  rw [hsy, hy_split, map_add, map_sub]
  cases hi : C₁.par i with
  | false =>
      have h0 : f yf i = 0 := hfyf i (by simp [hi])
      simp [bSign, h0]
  | true =>
      have h0 : f yt i = 0 := hfyt i (by simp [hi])
      simp [bSign, h0]

private lemma signLeft_mapLeft_comm {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : GradedComp K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ b (y : ι₁ → K), (∀ i, C₁.par i ≠ b → y i = 0) → (∀ i, C₁.par i ≠ b → f y i = 0))
    (x : ι₁ × ι₂ → K) :
    signLeft C₁.par (mapLeft f x) = mapLeft f (signLeft C₁.par x) := by
  ext ⟨i, j⟩
  let y : ι₁ → K := fun i' => x (i', j)
  let yf : ι₁ → K := fun i' => if C₁.par i' = false then y i' else 0
  let yt : ι₁ → K := fun i' => if C₁.par i' = true then y i' else 0
  have hy_split : y = yf + yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, h]
  have hsy : (fun i' => (bSign (C₁.par i') : K) * y i') = yf - yt := by
    ext i'; cases h : C₁.par i' <;> simp [yf, yt, bSign, h]
  have hff : ∀ i', C₁.par i' ≠ false → yf i' = 0 := fun i' hi => by simp [yf, hi]
  have hft : ∀ i', C₁.par i' ≠ true → yt i' = 0 := fun i' hi => by simp [yt, hi]
  have hfyf : ∀ i', C₁.par i' ≠ false → f yf i' = 0 := fun i' hi => hf false yf hff i' hi
  have hfyt : ∀ i', C₁.par i' ≠ true → f yt i' = 0 := fun i' hi => hf true yt hft i' hi
  change (bSign (C₁.par i) : K) * f y i = f (fun i' => (bSign (C₁.par i') : K) * y i') i
  rw [hsy, hy_split, map_add, map_sub]
  cases hi : C₁.par i with
  | false =>
      have h0 : f yt i = 0 := hfyt i (by simp [hi])
      simp [bSign, h0]
  | true =>
      have h0 : f yf i = 0 := hfyf i (by simp [hi])
      simp [bSign, h0]

private lemma graded_map_par_flip {K : Type*} [Field K] {p : ℕ}
    {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : GradedComp K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ h b y, y ∈ C₁.VSub h b → f y ∈ C₁.VSub (h + (p : ℤ)) (!b) ∨ f y ∈ C₁.VSub (h - (p : ℤ)) (!b))
    (b : Bool) (y : ι₁ → K) (hy : ∀ i, C₁.par i ≠ b → y i = 0) :
    ∀ i, C₁.par i ≠ !b → f y i = 0 := by
  let S : Finset ℤ := Finset.univ.image C₁.wt
  have hdecomp : y = ∑ h ∈ S, C₁.projHB h b y := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C₁.wt i)]
    · change y i = if C₁.wt i = C₁.wt i ∧ C₁.par i = b then y i else 0
      by_cases hp : C₁.par i = b
      · simp [hp]
      · simp [hp, hy i hp]
    · intro h _ hne
      change (if C₁.wt i = h ∧ C₁.par i = b then y i else 0) = 0
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  intro i hi
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  rcases hf h b (C₁.projHB h b y) (C₁.projHB_mem h b y) with h1 | h2
  · exact h1 i (Or.inr hi)
  · exact h2 i (Or.inr hi)

private lemma graded_map_par_pres {K : Type*} [Field K] {p : ℕ}
    {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : GradedComp K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K))
    (hf : ∀ h b y, y ∈ C₁.VSub h b → f y ∈ C₁.VSub h b)
    (b : Bool) (y : ι₁ → K) (hy : ∀ i, C₁.par i ≠ b → y i = 0) :
    ∀ i, C₁.par i ≠ b → f y i = 0 := by
  let S : Finset ℤ := Finset.univ.image C₁.wt
  have hdecomp : y = ∑ h ∈ S, C₁.projHB h b y := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (C₁.wt i)]
    · change y i = if C₁.wt i = C₁.wt i ∧ C₁.par i = b then y i else 0
      by_cases hp : C₁.par i = b
      · simp [hp]
      · simp [hp, hy i hp]
    · intro h _ hne
      change (if C₁.wt i = h ∧ C₁.par i = b then y i else 0) = 0
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
  intro i hi
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun h _ => ?_
  exact hf h b (C₁.projHB h b y) (C₁.projHB_mem h b y) i (Or.inr hi)

/-- Tensor product of two `GradedComp`s with Koszul sign `d_⊗ = d₁ ⊗ 1 + (-1)^{par₁} (1 ⊗ d₂)`. -/
private def tensorComp {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : GradedComp K p ι₁) (C₂ : GradedComp K p ι₂) :
    GradedComp K p (ι₁ × ι₂) where
  wt q := C₁.wt q.1 + C₂.wt q.2
  par q := xor (C₁.par q.1) (C₂.par q.2)
  d := mapLeft C₁.d + signLeft C₁.par ∘ₗ mapRight C₂.d
  d_sq x := by
    have hd1_par := graded_map_par_flip C₁ C₁.d (fun h b y hy => Or.inl (C₁.d_shift h b y hy))
    have hanti := signLeft_mapLeft_anticomm (ι₂ := ι₂) C₁ C₁.d hd1_par
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have h1 : mapLeft C₁.d (mapLeft C₁.d x) = 0 := by
      ext ⟨i, j⟩; exact congrFun (C₁.d_sq (fun i' => x (i', j))) i
    have h2 : signLeft C₁.par (mapRight C₂.d (signLeft C₁.par (mapRight C₂.d x))) = 0 := by
      rw [← signLeft_mapRight_comm, signLeft_sq]
      ext ⟨i, j⟩; exact congrFun (C₂.d_sq (fun j' => x (i, j'))) j
    rw [h1, h2, zero_add, add_zero, ← mapLeft_mapRight_comm, hanti (mapRight C₂.d x), neg_add_cancel]
  d_shift h b x hx := by
    intro ⟨i, j⟩ hij
    dsimp only at hij
    change mapLeft C₁.d x (i, j) + (bSign (C₁.par i) : K) * mapRight C₂.d x (i, j) = 0
    have h1 : mapLeft C₁.d x (i, j) = 0 := by
      change C₁.d (fun i' => x (i', j)) i = 0
      have hsupp : ∀ i', C₁.wt i' ≠ h - C₂.wt j ∨ C₁.par i' ≠ xor b (C₂.par j) → x (i', j) = 0 := by
        intro i' hi'
        apply hx (i', j)
        dsimp only
        rcases hi' with hw | hp
        · left; omega
        · right; intro hpar; apply hp
          rw [← hpar]; cases C₁.par i' <;> cases C₂.par j <;> rfl
      apply C₁.d_shift (h - C₂.wt j) (xor b (C₂.par j)) _ hsupp i
      rcases hij with hw | hp
      · left; omega
      · right; intro hpar; apply hp
        rw [hpar]; cases b <;> cases C₂.par j <;> rfl
    have h2 : mapRight C₂.d x (i, j) = 0 := by
      change C₂.d (fun j' => x (i, j')) j = 0
      have hsupp : ∀ j', C₂.wt j' ≠ h - C₁.wt i ∨ C₂.par j' ≠ xor (C₁.par i) b → x (i, j') = 0 := by
        intro j' hj'
        apply hx (i, j')
        dsimp only
        rcases hj' with hw | hp
        · left; omega
        · right; intro hpar; apply hp
          rw [← hpar]; cases C₁.par i <;> cases C₂.par j' <;> rfl
      apply C₂.d_shift (h - C₁.wt i) (xor (C₁.par i) b) _ hsupp j
      rcases hij with hw | hp
      · left; omega
      · right; intro hpar; apply hp
        rw [hpar]; cases C₁.par i <;> cases b <;> rfl
    rw [h1, h2, mul_zero, add_zero]

/-- Künneth cohomology vanishing bound for `tensorComp C₁ C₂`. -/
private lemma tensorComp_vanishes {K : Type*} [Field K] {p : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : GradedComp K p ι₁) (C₂ : GradedComp K p ι₂)
    (b₁ b₂ : ℤ)
    (h₁ : ∀ h < b₁, C₁.Vanishes h)
    (h₂ : ∀ h < b₂, C₂.Vanishes h) :
    ∀ h < b₁ + b₂, (tensorComp C₁ C₂).Vanishes h := by
  obtain ⟨s₁, π₁, hhom₁, hdπ₁, hπd₁, hπ₁V, hs₁V, hπ₁van⟩ := C₁.exists_homotopy_retract
  obtain ⟨s₂, π₂, hhom₂, hdπ₂, hπd₂, hπ₂V, hs₂V, hπ₂van⟩ := C₂.exists_homotopy_retract
  have hd1_par := graded_map_par_flip C₁ C₁.d (fun h b y hy => Or.inl (C₁.d_shift h b y hy))
  have hs1_par := graded_map_par_flip C₁ s₁ (fun h b y hy => Or.inr (hs₁V h b y hy))
  have hπ1_par := graded_map_par_pres C₁ π₁ hπ₁V
  let sT : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) :=
    mapLeft s₁ + signLeft C₁.par ∘ₗ mapLeft π₁ ∘ₗ mapRight s₂
  let πT : (ι₁ × ι₂ → K) →ₗ[K] (ι₁ × ι₂ → K) :=
    mapLeft π₁ ∘ₗ mapRight π₂
  have hhomT : ∀ x : ι₁ × ι₂ → K,
      (tensorComp C₁ C₂).d (sT x) + sT ((tensorComp C₁ C₂).d x) = x - πT x := by
    intro x
    simp only [tensorComp, sT, πT, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have t1 : mapLeft C₁.d (signLeft C₁.par (mapLeft π₁ (mapRight s₂ x))) = 0 := by
      have hanti := signLeft_mapLeft_anticomm (ι₂ := ι₂) C₁ C₁.d hd1_par (mapLeft π₁ (mapRight s₂ x))
      have h0 : mapLeft C₁.d (mapLeft π₁ (mapRight s₂ x)) = 0 := by
        ext ⟨i, j⟩
        exact congrFun (hdπ₁ (fun i' => mapRight s₂ x (i', j))) i
      rw [h0, map_zero] at hanti
      exact neg_eq_zero.mp hanti.symm
    have t2 : signLeft C₁.par (mapRight C₂.d (mapLeft s₁ x)) +
        mapLeft s₁ (signLeft C₁.par (mapRight C₂.d x)) = 0 := by
      rw [← mapLeft_mapRight_comm, signLeft_mapLeft_anticomm (ι₂ := ι₂) C₁ s₁ hs1_par, neg_add_cancel]
    have t3 : signLeft C₁.par (mapLeft π₁ (mapRight s₂ (mapLeft C₁.d x))) = 0 := by
      rw [← mapLeft_mapRight_comm, mapLeft_comp]
      have h0 : mapLeft (π₁ ∘ₗ C₁.d) (mapRight s₂ x) = 0 := by
        ext ⟨i, j⟩
        exact congrFun (hπd₁ (fun i' => mapRight s₂ x (i', j))) i
      rw [h0, map_zero]
    have t4 : signLeft C₁.par (mapRight C₂.d (signLeft C₁.par (mapLeft π₁ (mapRight s₂ x)))) =
        mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) := by
      rw [← signLeft_mapRight_comm, signLeft_sq, ← mapLeft_mapRight_comm, mapRight_comp]
    have t5 : signLeft C₁.par (mapLeft π₁ (mapRight s₂ (signLeft C₁.par (mapRight C₂.d x)))) =
        mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x) := by
      rw [← signLeft_mapRight_comm, ← signLeft_mapLeft_comm (ι₂ := ι₂) C₁ π₁ hπ1_par, signLeft_sq, mapRight_comp]
    have hD1 : mapLeft C₁.d (mapLeft s₁ x) + mapLeft s₁ (mapLeft C₁.d x) = x - mapLeft π₁ x := by
      ext ⟨i, j⟩; exact congrFun (hhom₁ (fun i' => x (i', j))) i
    have hD2 : mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) + mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x) =
        mapLeft π₁ x - mapLeft π₁ (mapRight π₂ x) := by
      rw [← map_add, ← map_sub]
      congr 1
      ext ⟨i, j⟩; exact congrFun (hhom₂ (fun j' => x (i, j'))) j
    rw [t1, t3, t4, t5, add_zero, zero_add]
    calc _ = (mapLeft C₁.d (mapLeft s₁ x) + mapLeft s₁ (mapLeft C₁.d x)) +
             (signLeft C₁.par (mapRight C₂.d (mapLeft s₁ x)) +
               mapLeft s₁ (signLeft C₁.par (mapRight C₂.d x))) +
             (mapLeft π₁ (mapRight (C₂.d ∘ₗ s₂) x) + mapLeft π₁ (mapRight (s₂ ∘ₗ C₂.d) x)) := by abel
         _ = (x - mapLeft π₁ x) + 0 + (mapLeft π₁ x - mapLeft π₁ (mapRight π₂ x)) := by
               rw [hD1, t2, hD2]
         _ = x - mapLeft π₁ (mapRight π₂ x) := by abel
  have hwt_pres : ∀ (C : GradedComp K p ι₁) (f : (ι₁ → K) →ₗ[K] (ι₁ → K)) (δ : ℤ),
      (∀ h b y, y ∈ C.VSub h b → f y ∈ C.VSub (h + δ) b ∨ f y ∈ C.VSub (h + δ) (!b)) →
      ∀ h (y : ι₁ → K), (∀ i, C.wt i ≠ h → y i = 0) → (∀ i, C.wt i ≠ h + δ → f y i = 0) := by
    intro C f δ hf h y hy i hi
    have hdecomp : y = C.projHB h false y + C.projHB h true y := by
      ext i'
      by_cases hwi : C.wt i' = h
      · cases hpi : C.par i' <;> simp [GradedComp.projHB, hwi, hpi]
      · simp [GradedComp.projHB, hwi, hy i' hwi]
    rw [hdecomp, map_add, Pi.add_apply]
    have h0 : ∀ b : Bool, f (C.projHB h b y) i = 0 := fun b => by
      rcases hf h b _ (C.projHB_mem h b y) with h1 | h2
      · exact h1 i (Or.inl hi)
      · exact h2 i (Or.inl hi)
    rw [h0 false, h0 true, add_zero]
  have hwt_pres₂ : ∀ (f : (ι₂ → K) →ₗ[K] (ι₂ → K)) (δ : ℤ),
      (∀ h b y, y ∈ C₂.VSub h b → f y ∈ C₂.VSub (h + δ) b ∨ f y ∈ C₂.VSub (h + δ) (!b)) →
      ∀ h (y : ι₂ → K), (∀ j, C₂.wt j ≠ h → y j = 0) → (∀ j, C₂.wt j ≠ h + δ → f y j = 0) := by
    intro f δ hf h y hy j hj
    have hdecomp : y = C₂.projHB h false y + C₂.projHB h true y := by
      ext j'
      by_cases hwj : C₂.wt j' = h
      · cases hpj : C₂.par j' <;> simp [GradedComp.projHB, hwj, hpj]
      · simp [GradedComp.projHB, hwj, hy j' hwj]
    rw [hdecomp, map_add, Pi.add_apply]
    have h0 : ∀ b : Bool, f (C₂.projHB h b y) j = 0 := fun b => by
      rcases hf h b _ (C₂.projHB_mem h b y) with h1 | h2
      · exact h1 j (Or.inl hj)
      · exact h2 j (Or.inl hj)
    rw [h0 false, h0 true, add_zero]
  have hπ₁_zero_wt : ∀ h < b₁, ∀ y : ι₁ → K, (∀ i, C₁.wt i ≠ h → y i = 0) → π₁ y = 0 := by
    intro h hlt y hy
    have hdecomp : y = C₁.projHB h false y + C₁.projHB h true y := by
      ext i'
      by_cases hwi : C₁.wt i' = h
      · cases hpi : C₁.par i' <;> simp [GradedComp.projHB, hwi, hpi]
      · simp [GradedComp.projHB, hwi, hy i' hwi]
    rw [hdecomp, map_add, hπ₁van h (h₁ h hlt) false _ (C₁.projHB_mem _ _ _),
        hπ₁van h (h₁ h hlt) true _ (C₁.projHB_mem _ _ _), add_zero]
  have hπ₂_zero_wt : ∀ h < b₂, ∀ y : ι₂ → K, (∀ j, C₂.wt j ≠ h → y j = 0) → π₂ y = 0 := by
    intro h hlt y hy
    have hdecomp : y = C₂.projHB h false y + C₂.projHB h true y := by
      ext j'
      by_cases hwj : C₂.wt j' = h
      · cases hpj : C₂.par j' <;> simp [GradedComp.projHB, hwj, hpj]
      · simp [GradedComp.projHB, hwj, hy j' hwj]
    rw [hdecomp, map_add, hπ₂van h (h₂ h hlt) false _ (C₂.projHB_mem _ _ _),
        hπ₂van h (h₂ h hlt) true _ (C₂.projHB_mem _ _ _), add_zero]
  intro h hh x hx_wt hx_cyc
  have hx_wt' : ∀ i' j', C₁.wt i' + C₂.wt j' ≠ h → x (i', j') = 0 :=
    fun i' j' hne => hx_wt (i', j') hne
  have hπT0 : πT x = 0 := by
    ext ⟨i, j⟩
    change π₁ (fun i' => π₂ (fun j' => x (i', j')) j) i = 0
    by_cases hsum : C₁.wt i + C₂.wt j = h
    · by_cases hlt2 : C₂.wt j < b₂
      · have hzero : (fun i' : ι₁ => π₂ (fun j' => x (i', j')) j) = 0 := by
          ext i'
          let y : ι₂ → K := fun j' => x (i', j')
          by_cases heq : h - C₁.wt i' = C₂.wt j
          · have h0 := hπ₂_zero_wt (C₂.wt j) hlt2 y (fun j' hj' => hx_wt' i' j' (by omega))
            exact congrFun h0 j
          · exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
              (h - C₁.wt i') y (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
        rw [hzero, map_zero]; rfl
      · have hlt1 : C₁.wt i < b₁ := by omega
        have hsupp : ∀ i', C₁.wt i' ≠ C₁.wt i → π₂ (fun j' => x (i', j')) j = 0 := by
          intro i' hi'
          exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
            (h - C₁.wt i') (fun j' => x (i', j')) (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
        exact congrFun (hπ₁_zero_wt (C₁.wt i) hlt1 _ hsupp) i
    · have hsupp : ∀ i', C₁.wt i' ≠ h - C₂.wt j → π₂ (fun j' => x (i', j')) j = 0 := by
        intro i' hi'
        exact hwt_pres₂ π₂ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₂V h' b' u hu))
          (h - C₁.wt i') (fun j' => x (i', j')) (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
      exact hwt_pres C₁ π₁ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₁V h' b' u hu))
        (h - C₂.wt j) _ hsupp i (by omega)
  refine ⟨sT x, ?_, ?_⟩
  · intro ⟨i, j⟩ hij
    change C₁.wt i + C₂.wt j ≠ h - (p : ℤ) at hij
    change s₁ (fun i' => x (i', j)) i +
      (bSign (C₁.par i) : K) * π₁ (fun i' => s₂ (fun j' => x (i', j')) j) i = 0
    have h1 : s₁ (fun i' => x (i', j)) i = 0 := by
      refine hwt_pres C₁ s₁ (-(p : ℤ))
        (fun h' b' u hu => Or.inr (by simpa [sub_eq_add_neg] using hs₁V h' b' u hu))
        (h - C₂.wt j) _ (fun i' hi' => hx_wt' i' j (by omega)) i (by omega)
    have h2 : π₁ (fun i' => s₂ (fun j' => x (i', j')) j) i = 0 := by
      have hsupp : ∀ i', C₁.wt i' ≠ h - (p : ℤ) - C₂.wt j → s₂ (fun j' => x (i', j')) j = 0 := by
        intro i' hi'
        refine hwt_pres₂ s₂ (-(p : ℤ))
          (fun h' b' u hu => Or.inr (by simpa [sub_eq_add_neg] using hs₂V h' b' u hu))
          (h - C₁.wt i') _ (fun j' hj' => hx_wt' i' j' (by omega)) j (by omega)
      exact hwt_pres C₁ π₁ 0 (fun h' b' u hu => Or.inl (by simpa using hπ₁V h' b' u hu))
        (h - (p : ℤ) - C₂.wt j) _ hsupp i (by omega)
    rw [h1, h2, mul_zero, add_zero]
  · have h := hhomT x
    rw [hx_cyc, map_zero, add_zero, hπT0, sub_zero] at h
    exact h

end TensorComp

end Kunneth

/-! ### Section 5: Modularized steps for Lemma 6 -/

section FiberProof

variable {L' : Type*} [Field L']

/-- Filtration degree on `ExtMod L' m n` relative to `S ⊆ Fin m` and `i₀ : Fin n`. -/
def filDeg (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) : ℤ :=
  2 * ((M ∩ S).card : ℤ) + ((p : ℤ) - 2) * (if i₀ ∈ I then 1 else 0) +
    (p : ℤ) * ((I.erase i₀).card : ℤ)

/-- Projection onto filtration degree `f`. -/
def filProj (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f : ℤ) :
    ExtMod L' m n →ₗ[L'] ExtMod L' m n where
  toFun x q := if filDeg p S i₀ q.1 q.2 = f then x q else 0
  map_add' x y := by ext ⟨M, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨M, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma filProj_apply (p : ℕ) {m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f : ℤ)
    (x : ExtMod L' m n) (M : Finset (Fin m)) (I : Finset (Fin n)) :
    filProj (L' := L') p S i₀ f x (M, I) = if filDeg p S i₀ M I = f then x (M, I) else 0 := rfl

private lemma filProj_isWeight {p m n : ℕ} (S : Finset (Fin m)) (i₀ : Fin n) (f h : ℤ)
    {x : ExtMod L' m n} (hx : ExtMod.IsWeight p h x) :
    ExtMod.IsWeight p h (filProj (L' := L') p S i₀ f x) := fun M I hne => by
  simp [filProj_apply, hx M I hne]

private lemma filDeg_nonneg {p m n : ℕ} (hp2 : 2 < p) (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) :
    0 ≤ filDeg p S i₀ M I := by
  unfold filDeg
  have hterm : (0 : ℤ) ≤ (p : ℤ) * ((I.erase i₀).card : ℤ) :=
    mul_nonneg (by omega) (Nat.cast_nonneg _)
  split_ifs <;> omega

private lemma filDeg_le {p m n : ℕ} (hp2 : 2 < p) (S : Finset (Fin m)) (i₀ : Fin n)
    (M : Finset (Fin m)) (I : Finset (Fin n)) :
    filDeg p S i₀ M I ≤ 2 * (m : ℤ) + (p : ℤ) * (n : ℤ) := by
  unfold filDeg
  have hM : (M ∩ S).card ≤ m := (Finset.card_le_univ _).trans (by simp)
  have hI : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  split_ifs with hi
  · have herase : (I.erase i₀).card + 1 = I.card := Finset.card_erase_add_one hi
    have h1 : ((p : ℤ) - 2) * 1 + (p : ℤ) * ((I.erase i₀).card : ℤ) ≤ (p : ℤ) * (I.card : ℤ) := by
      have : ((I.erase i₀).card : ℤ) + 1 = (I.card : ℤ) := by exact_mod_cast herase
      nlinarith
    have h2 : (p : ℤ) * (I.card : ℤ) ≤ (p : ℤ) * (n : ℤ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by omega)
    omega
  · have herase : (I.erase i₀).card = I.card := by rw [Finset.erase_eq_of_notMem hi]
    have h2 : (p : ℤ) * ((I.erase i₀).card : ℤ) ≤ (p : ℤ) * (n : ℤ) := by
      rw [herase]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by omega)
    omega

/-- Any `ExtMod L' m n` with `koszulDiff p u τ` forms a `GradedComp`. -/
private def extModGradedComp {p m n : ℕ} [CharP L' p] (hp : p.Prime)
    (u : Fin n → Fin m → L') (τ : Fin n → L') :
    GradedComp L' p (Finset (Fin m) × Finset (Fin n)) where
  wt q := ExtMod.elemWeight p q.1 q.2
  par q := decide (q.2.card % 2 = 1)
  d := ExtMod.koszulDiff p u τ
  d_sq := ExtMod.koszulDiff_sq hp u τ
  d_shift h b x hx := by
    intro ⟨M, I⟩ hMI
    dsimp only at hMI
    rw [ExtMod.koszulDiff_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ExtMod.mulA_apply]
    have hterm1 : ∑ J ∈ M.powerset, (SqZeroAlg.linForm (u k)).coeff J *
        ExtMod.eps k x (M \ J, I) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      by_cases hJ1 : J.card = 1
      · rw [ExtMod.eps_apply]
        by_cases hk : k ∈ I
        · rw [ite_eq_left hk]
          have hsub := Finset.mem_powerset.mp hJ
          have hcardM := Finset.card_sdiff_add_card_eq_card hsub
          have hcardI := Finset.card_erase_add_one hk
          have h0 : x (M \ J, I.erase k) = 0 := by
            apply hx (M \ J, I.erase k)
            dsimp only
            rcases hMI with hw | hpar
            · left
              unfold ExtMod.elemWeight at hw ⊢
              have hcM : ((M \ J).card : ℤ) + 1 = (M.card : ℤ) := by omega
              have hcI : ((I.erase k).card : ℤ) + 1 = (I.card : ℤ) := by omega
              intro heq; apply hw; nlinarith
            · right
              intro heq
              apply hpar
              cases b <;> simp at heq ⊢ <;> omega
          rw [h0, mul_zero, mul_zero]
        · rw [ite_eq_right hk, mul_zero]
      · rw [SqZeroAlg.linForm_coeff_of_card_ne_one (u k) hJ1, zero_mul]
    have hterm2 : ∑ J ∈ M.powerset, ((SqZeroAlg.linForm (u k)) ^ (p - 1)).coeff J *
        ExtMod.iota k x (M \ J, I) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      rw [SqZeroAlg.linForm_pow_coeff]
      split_ifs with hJp
      · rw [ExtMod.iota_apply]
        by_cases hk : k ∉ I
        · rw [ite_eq_left hk]
          have hsub := Finset.mem_powerset.mp hJ
          have hcardM := Finset.card_sdiff_add_card_eq_card hsub
          have hcardI := Finset.card_insert_of_notMem hk
          have hp1 := hp.one_le
          have h0 : x (M \ J, insert k I) = 0 := by
            apply hx (M \ J, insert k I)
            dsimp only
            rcases hMI with hw | hpar
            · left
              unfold ExtMod.elemWeight at hw ⊢
              have hcM : ((M \ J).card : ℤ) + ((p : ℤ) - 1) = (M.card : ℤ) := by omega
              have hcI : ((insert k I).card : ℤ) = (I.card : ℤ) + 1 := by omega
              intro heq; apply hw; nlinarith
            · right
              intro heq
              apply hpar
              cases b <;> simp at heq ⊢ <;> omega
          rw [h0, mul_zero, mul_zero]
        · rw [ite_eq_right hk, mul_zero]
      · rw [zero_mul]
    rw [hterm1, hterm2, mul_zero, add_zero]

/-- Exterior factor on `Fin d` with zero differential. -/
private def zeroDiffGradedComp (p d : ℕ) : GradedComp L' p (Finset (Fin d)) where
  wt I := ((p : ℤ) - 2) * (I.card : ℤ)
  par I := decide (I.card % 2 = 1)
  d := 0
  d_sq _ := rfl
  d_shift _ _ _ _ _ _ := rfl

private lemma zeroDiffGradedComp_vanishes {p d : ℕ} (hp2 : 2 < p) :
    ∀ h < (0 : ℤ), (zeroDiffGradedComp (L' := L') p d).Vanishes h := by
  intro h hh x hx _
  refine ⟨0, fun _ _ => rfl, ?_⟩
  ext I
  symm
  apply hx I
  change ((p : ℤ) - 2) * (I.card : ℤ) ≠ h
  have : 0 ≤ ((p : ℤ) - 2) * (I.card : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  omega

/-- Evaluation `MvPolynomial (Fin n) L' →ₐ[L'] SqZeroAlg L' m` at `linForm (v k)` preserves homogeneity. -/
private lemma aeval_linForm_isHomog {m n d : ℕ} (v : Fin n → Fin m → L')
    {P : MvPolynomial (Fin n) L'} (hP : P.IsHomogeneous d) :
    (MvPolynomial.aeval (fun k => SqZeroAlg.linForm (v k)) P).IsHomog d := by
  rw [P.as_sum, map_sum]
  intro T hT
  rw [SqZeroAlg.sum_coeff]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs_deg : s.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (hP.coeff_eq_zero hne)
  have hmon : (MvPolynomial.aeval (fun k => SqZeroAlg.linForm (v k))
      (MvPolynomial.monomial s (P.coeff s))).IsHomog s.degree := by
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
    apply SqZeroAlg.IsHomog.smul
    rw [Finsupp.prod, Finsupp.degree]
    have hprod : ∀ (t : Finset (Fin n)),
        (∏ k ∈ t, (SqZeroAlg.linForm (v k)) ^ s k).IsHomog (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using SqZeroAlg.IsHomog.one
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have h1 : ((SqZeroAlg.linForm (v a)) ^ s a).IsHomog (s a) := by
            simpa [mul_one] using (SqZeroAlg.IsHomog.linForm (v a)).pow (s a)
          exact h1.mul ih
    exact hprod s.support
  rw [hs_deg] at hmon
  exact hmon T hT

/-- In a finite-dimensional vector space of dimension `r`, any nonzero vector `v0` extends to
    a linearly independent `r`-tuple `w : Fin r → V` with `w 0 = v0`. -/
private lemma exists_basis_with_first {V : Type*} [AddCommGroup V] [Module L' V]
    [Module.Finite L' V] {r : ℕ} (hr : Module.finrank L' V = r)
    (v0 : V) (hv0 : v0 ≠ 0) :
    ∃ (hr_pos : 1 ≤ r) (w : Fin r → V),
      w ⟨0, by omega⟩ = v0 ∧ LinearIndependent L' w := by
  let V0 : Submodule L' V := Submodule.span L' ({v0} : Set V)
  have hV0_dim : Module.finrank L' V0 = 1 := finrank_span_singleton hv0
  have hr_pos : 1 ≤ r := by
    have hle : Module.finrank L' V0 ≤ Module.finrank L' V := Submodule.finrank_le V0
    omega
  obtain ⟨V1, hcompl⟩ := Submodule.exists_isCompl V0
  have hV1_dim : Module.finrank L' V1 = r - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hV0_dim, hr] at hsum
    omega
  let b0 := Module.Basis.ofVectorSpace L' V1
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex L' V1) := Module.Finite.finite_basis b0
  let : Fintype (Module.Basis.ofVectorSpaceIndex L' V1) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex L' V1) = r - 1 := by
    rw [← Module.finrank_eq_card_basis b0, hV1_dim]
  let bV1 : Module.Basis (Fin (r - 1)) L' V1 := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let w : Fin r → V := fun k =>
    if hk : (k : ℕ) = 0 then v0 else (bV1 ⟨(k : ℕ) - 1, by omega⟩ : V)
  refine ⟨hr_pos, w, by simp [w], ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : ∑ k : Fin r, c k • w k =
      c ⟨0, by omega⟩ • v0 +
      ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))]
    refine congrArg₂ (· + ·) (by simp [w]) ?_
    symm
    refine Finset.sum_nbij
      (fun j : Fin (r - 1) => (⟨(j : ℕ) + 1, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
    · intro j _; simp [Fin.ext_iff]
    · intro a _ b _ hab
      ext; have := congrArg Fin.val hab; dsimp at this; omega
    · intro k hk
      have hne : (k : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      exact ⟨⟨(k : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _
      have hne : (j : ℕ) + 1 ≠ 0 := by omega
      simp only [w, dite_eq_right hne]
      have hjeq : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (r - 1)) = j := Fin.ext rfl
      rw [hjeq]
  rw [hsplit] at hc
  have hmem0 : c ⟨0, by omega⟩ • v0 ∈ V0 :=
    Submodule.smul_mem V0 _ (Submodule.subset_span (Set.mem_singleton v0))
  have hmem1 : ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V) ∈ V1 :=
    Submodule.sum_mem V1 fun j _ => Submodule.smul_mem V1 _ (bV1 j).2
  have hneg : c ⟨0, by omega⟩ • v0 =
      -(∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • (bV1 j : V)) :=
    eq_neg_of_add_eq_zero_left hc
  have hboth : c ⟨0, by omega⟩ • v0 ∈ V0 ⊓ V1 := ⟨hmem0, hneg ▸ V1.neg_mem hmem1⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
  have hc0 : c ⟨0, by omega⟩ = 0 := (smul_eq_zero.mp hboth).resolve_right hv0
  have hsum0 : ∑ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ • bV1 j = 0 := by
    apply Subtype.ext
    rw [hboth, zero_add] at hc
    simpa using hc
  have hcj : ∀ j : Fin (r - 1), c ⟨(j : ℕ) + 1, by omega⟩ = 0 :=
    Fintype.linearIndependent_iff.mp bV1.linearIndependent _ hsum0
  intro k
  by_cases hk : (k : ℕ) = 0
  · have : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [this]; exact hc0
  · have : k = ⟨((k : ℕ) - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this]; exact hcj ⟨(k : ℕ) - 1, by omega⟩

/-- Step 1 of Lemma 6: build an adapted basis `v : Fin n → Fin m → L'` of `rowSpace u`
    together with change-of-basis matrices `P, Q`. -/
private lemma exists_adapted_basis {m n m' r : ℕ}
    (u : Fin n → Fin m → L')
    (hli : LinearIndependent L' u)
    (β : Fin n → L')
    (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin n, β i * u i a))
    (hr : r = Module.finrank L' (supportedOn (rowSpace (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → L')
    (hu'_li : LinearIndependent L' u')
    (hu'_span : rowSpace (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → L') →ₗ[L'] (Fin m' → L'))
        (rowSpace (Matrix.of u))) :
    ∃ (hr_pos : 1 ≤ r) (hr_le : r ≤ n) (v : Fin n → Fin m → L')
      (P Q : Matrix (Fin n) (Fin n) L'),
      v ⟨0, by omega⟩ = (fun a => ∑ i : Fin n, β i * u i a) ∧
      (∀ k : Fin n, (k : ℕ) < r → ∀ a, a ∉ S → v k a = 0) ∧
      (∀ k : Fin (n - r), ∀ j : Fin m', v ⟨r + (k : ℕ), by omega⟩ (eI j).1 = u' k j) ∧
      (∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j) ∧
      (∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j) ∧
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ j : Fin n, P ⟨0, by omega⟩ j = β j) := by
  let U : Submodule L' (Fin m → L') := rowSpace (Matrix.of u)
  let W : Submodule L' (Fin m → L') := supportedOn U S
  let projI : (Fin m → L') →ₗ[L'] (Fin m' → L') :=
    { toFun := fun f j => f (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Lvec : Fin m → L' := fun a => ∑ i : Fin n, β i * u i a
  have hLvec_sum : Lvec = ∑ i : Fin n, β i • u i := by
    ext a; simp [Lvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLvec_ne : Lvec ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := hβ
    exact hi₀ (Fintype.linearIndependent_iff.mp hli β (hLvec_sum.symm.trans h0) i₀)
  have hLvec_U : Lvec ∈ U := by
    rw [hLvec_sum]
    exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U (β i) (Submodule.subset_span ⟨i, rfl⟩)
  have hLvec_W : Lvec ∈ W := by
    refine ⟨hLvec_U, fun a ha => ?_⟩
    rw [hS] at ha
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  have hU_dim : Module.finrank L' U = n := by
    change Module.finrank L' (Submodule.span L' (Set.range u)) = n
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW_dim : Module.finrank L' W = r := hr.symm
  have hr_le : r ≤ n := by
    have hle : Module.finrank L' W ≤ Module.finrank L' U := Submodule.finrank_mono (supportedOn_le U S)
    omega
  -- Build a basis `w : Fin r → Fin m → L'` of `W` with `w 0 = Lvec`
  obtain ⟨hr_pos, wSub, hwSub_0, hwSub_li⟩ :=
    exists_basis_with_first (L' := L') hW_dim (⟨Lvec, hLvec_W⟩ : W)
      (fun h => hLvec_ne (congrArg Subtype.val h))
  let w : Fin r → Fin m → L' := fun k => (wSub k).1
  have hw_0 : w ⟨0, by omega⟩ = Lvec := congrArg Subtype.val hwSub_0
  have hw_W : ∀ k : Fin r, w k ∈ W := fun k => (wSub k).2
  have hw_li : LinearIndependent L' w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hwSub_li c ?_
    apply Subtype.ext
    simpa [w] using hc
  -- Lift each `u' k` to `z k ∈ U`
  have hz_ex : ∀ k : Fin (n - r), ∃ y ∈ U, projI y = u' k := by
    intro k
    have hmem : u' k ∈ rowSpace (Matrix.of u') := Submodule.subset_span ⟨k, rfl⟩
    rw [hu'_span, Submodule.mem_map] at hmem
    exact hmem
  let z : Fin (n - r) → Fin m → L' := fun k => Classical.choose (hz_ex k)
  have hz_U : ∀ k : Fin (n - r), z k ∈ U := fun k => (Classical.choose_spec (hz_ex k)).1
  have hz_proj : ∀ k : Fin (n - r), projI (z k) = u' k := fun k => (Classical.choose_spec (hz_ex k)).2
  let v : Fin n → Fin m → L' := fun k =>
    if hk : (k : ℕ) < r then w ⟨k, hk⟩ else z ⟨(k : ℕ) - r, by omega⟩
  have hv_0 : v ⟨0, by omega⟩ = Lvec := by
    have hlt : (0 : ℕ) < r := by omega
    simp only [v, dite_eq_left hlt]
    exact hw_0
  have hv_U : ∀ k : Fin n, v k ∈ U := by
    intro k; dsimp only [v]; split_ifs
    · exact (hw_W _).1
    · exact hz_U _
  have hv_W : ∀ k : Fin n, (k : ℕ) < r → v k ∈ W := fun k hk => by
    simp only [v, dite_eq_left hk]; exact hw_W ⟨k, hk⟩
  have hv_proj : ∀ k : Fin (n - r), projI (v ⟨r + (k : ℕ), by omega⟩) = u' k := by
    intro k
    have hnot : ¬(r + (k : ℕ) < r) := by omega
    simp only [v, dite_eq_right hnot]
    have hfin : (⟨r + (k : ℕ) - r, by omega⟩ : Fin (n - r)) = k := Fin.ext (by dsimp; omega)
    rw [hfin, hz_proj k]
  have hv_li : LinearIndependent L' v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hproj : projI (∑ k : Fin n, c k • v k) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hproj
    have hproj_u' : ∑ k : Fin (n - r), c ⟨r + (k : ℕ), by omega⟩ • u' k = 0 := by
      have hsplit : ∑ k : Fin n, projI (c k • v k) =
          ∑ k : Fin (n - r), c ⟨r + (k : ℕ), by omega⟩ • u' k := by
        have hlt0 : ∀ k : Fin n, (k : ℕ) < r → projI (c k • v k) = 0 := fun k hk => by
          rw [map_smul]
          have h0 : projI (v k) = 0 := by
            ext j; exact (hv_W k hk).2 (eI j).1 (eI j).2
          rw [h0, smul_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
        rw [Finset.sum_eq_zero (fun k hk => hlt0 k (Finset.mem_filter.mp hk).2), zero_add]
        symm
        refine Finset.sum_nbij
          (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hab
          ext; have := congrArg Fin.val hab; dsimp at this; omega
        · intro k hk
          have hge := (Finset.mem_filter.mp hk).2
          exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro j _
          rw [map_smul, hv_proj j]
      rwa [hsplit] at hproj
    have hc_hi : ∀ j : Fin (n - r), c ⟨r + (j : ℕ), by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hu'_li _ hproj_u'
    have hc_ge : ∀ k : Fin n, ¬((k : ℕ) < r) → c k = 0 := fun k hk => by
      have hkeq : k = ⟨r + ((k : ℕ) - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hkeq]; exact hc_hi ⟨(k : ℕ) - r, by omega⟩
    have hw_sum : ∑ j : Fin r, c ⟨(j : ℕ), by omega⟩ • w j = 0 := by
      rw [← hc]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
      have hhi0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬((k : ℕ) < r)), c k • v k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hc_ge k (Finset.mem_filter.mp hk).2, zero_smul]
      rw [hhi0, add_zero]
      refine Finset.sum_nbij'
        (fun k => if hk : (k : ℕ) < r then ⟨k, hk⟩ else ⟨0, by omega⟩)
        (fun j => ⟨(j : ℕ), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro j _; simp [j.2]
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [dite_eq_left hlt]
      · intro j _
        have hlt : (j : ℕ) < r := j.2
        rw [dite_eq_left hlt]
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        rw [dite_eq_left hlt]
        simp only [v, dite_eq_left hlt]
    have hc_lo : ∀ j : Fin r, c ⟨(j : ℕ), by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hw_li _ hw_sum
    intro k
    by_cases hk : (k : ℕ) < r
    · exact hc_lo ⟨k, hk⟩
    · exact hc_ge k hk
  have hU_eq_span_v : U = Submodule.span L' (Set.range v) := by
    have hle : Submodule.span L' (Set.range v) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hv_U k
    have hdim : Module.finrank L' (Submodule.span L' (Set.range v)) = Module.finrank L' U := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin, hU_dim]
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
  have hP_ex : ∀ i : Fin n, ∃ row : Fin n → L', v i = ∑ j : Fin n, row j • u j := by
    intro i
    have hmem : v i ∈ Submodule.span L' (Set.range u) := hv_U i
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  have hQ_ex : ∀ i : Fin n, ∃ row : Fin n → L', u i = ∑ j : Fin n, row j • v j := by
    intro i
    have hmem : u i ∈ Submodule.span L' (Set.range v) := by
      rw [← hU_eq_span_v]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  let P : Matrix (Fin n) (Fin n) L' := Matrix.of fun i j => Classical.choose (hP_ex i) j
  let Q : Matrix (Fin n) (Fin n) L' := Matrix.of fun i j => Classical.choose (hQ_ex i) j
  have hv_eq_Pu : ∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j :=
    fun i => Classical.choose_spec (hP_ex i)
  have hu_eq_Qv : ∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j :=
    fun i => Classical.choose_spec (hQ_ex i)
  have hPQ : P * Q = 1 := by
    ext i k
    have hv1 : ∑ l : Fin n, (P * Q) i l • v l = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • v l := by
      have hL : ∑ l : Fin n, (P * Q) i l • v l = v i := by
        rw [hv_eq_Pu i]
        simp_rw [hu_eq_Qv, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • v l = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ l : Fin n, ((P * Q) i l - (1 : Matrix (Fin n) (Fin n) L') i l) • v l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hv1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li _ h0 k)
  have hQP : Q * P = 1 := by
    ext i k
    have hu1 : ∑ l : Fin n, (Q * P) i l • u l = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • u l := by
      have hL : ∑ l : Fin n, (Q * P) i l • u l = u i := by
        rw [hu_eq_Qv i]
        simp_rw [hv_eq_Pu, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) L') i l • u l = u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ l : Fin n, ((Q * P) i l - (1 : Matrix (Fin n) (Fin n) L') i l) • u l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hu1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 k)
  have hP0_eq_β : ∀ j : Fin n, P ⟨0, by omega⟩ j = β j := by
    have h1 : ∑ j : Fin n, P ⟨0, by omega⟩ j • u j = ∑ j : Fin n, β j • u j := by
      rw [← hv_eq_Pu ⟨0, by omega⟩, hv_0, hLvec_sum]
    have h0 : ∑ j : Fin n, (P ⟨0, by omega⟩ j - β j) • u j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
    exact fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 j)
  exact ⟨hr_pos, hr_le, v, P, Q, hv_0, fun k hk => (hv_W k hk).2,
    fun k j => congrFun (hv_proj k) j, hv_eq_Pu, hu_eq_Qv, hPQ, hQP, hP0_eq_β⟩

/-- Steps 2–4 of Lemma 6: weight-preserving conjugation from `koszulDiff p u (β^p)`
    to the standard differential `D_std`. -/
private lemma conj_to_standard_diff {p m n : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u v : Fin n → Fin m → L') (β : Fin n → L') (i₀ : Fin n)
    (P Q : Matrix (Fin n) (Fin n) L')
    (hv_eq_Pu : ∀ i : Fin n, v i = ∑ j : Fin n, P i j • u j)
    (hu_eq_Qv : ∀ i : Fin n, u i = ∑ j : Fin n, Q i j • v j)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP0_eq_β : ∀ j : Fin n, P i₀ j = β j) :
    ∃ Ψ : ExtMod L' m n ≃ₗ[L'] ExtMod L' m n,
      (∀ h x, ExtMod.IsWeight p h x → ExtMod.IsWeight p h (Ψ x)) ∧
      (∀ h y, ExtMod.IsWeight p h y → ExtMod.IsWeight p h (Ψ.symm y)) ∧
      (∀ x, Ψ (ExtMod.koszulDiff p u (fun i => (β i) ^ p) x) =
        genDiff (fun k => SqZeroAlg.linForm (v k))
                (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) (Ψ x)) := by
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_left_inv hQP
  have hβQ : ∀ k : Fin n, ∑ j : Fin n, β j * Q j k = if k = i₀ then 1 else 0 := by
    intro k
    have h1 := congrFun (congrFun hPQ i₀) k
    simp only [Matrix.mul_apply, Matrix.one_apply, hP0_eq_β] at h1
    rw [h1]
    by_cases hk : k = i₀
    · simp [hk]
    · simp [hk, Ne.symm hk]
  obtain ⟨e1, he1_wt, he1_inv, he1_conj⟩ := exists_basis_change_conj (m := m) (p := p) P hPdet
  let evalV : MvPolynomial (Fin n) L' →ₐ[L'] SqZeroAlg L' m :=
    MvPolynomial.aeval (fun k => SqZeroAlg.linForm (v k))
  let U_poly : Fin n → MvPolynomial (Fin n) L' :=
    fun j => ∑ k : Fin n, MvPolynomial.C (Q j k) * MvPolynomial.X k
  let B_poly : Fin n → MvPolynomial (Fin n) L' :=
    fun k => ∑ j : Fin n, MvPolynomial.C (Q j k * (β j) ^ p) * (U_poly j) ^ (p - 1)
  have hevalV_U : ∀ j : Fin n, evalV (U_poly j) = SqZeroAlg.linForm (u j) := by
    intro j
    simp only [U_poly, map_sum, map_mul, evalV, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      ← Algebra.smul_def, ← SqZeroAlg.linForm_smul, ← SqZeroAlg.linForm_sum, ← hu_eq_Qv j]
  have hlinForm_v : ∀ k : Fin n,
      ∑ j : Fin n, P k j • SqZeroAlg.linForm (u j) = SqZeroAlg.linForm (v k) := by
    intro k
    simp only [← SqZeroAlg.linForm_smul, ← SqZeroAlg.linForm_sum, ← hv_eq_Pu k]
  have hevalV_B : ∀ k : Fin n,
      evalV (B_poly k) = ∑ j : Fin n, P⁻¹ j k • ((β j) ^ p • (SqZeroAlg.linForm (u j)) ^ (p - 1)) := by
    intro k
    rw [hPinv]
    simp only [B_poly, map_sum, map_mul, map_pow, hevalV_U]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [evalV]
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← map_pow, ← map_mul, ← Algebra.smul_def, mul_smul]
  have hU_hom : ∀ j : Fin n, (U_poly j).IsHomogeneous 1 := fun j =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun k _ =>
      MvPolynomial.isHomogeneous_C_mul_X (Q j k) k
  have hB_hom : ∀ k : Fin n, (B_poly k).IsHomogeneous (p - 1) := fun k =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ (p - 1) fun j _ => by
      have h1 := (hU_hom j).pow (p - 1)
      rw [one_mul] at h1
      exact h1.C_mul _
  have : CharP (MvPolynomial (Fin n) L') p :=
    ⟨fun x => by
      rw [← CharP.cast_eq_zero_iff L' p x, ← map_natCast MvPolynomial.C x]
      exact ⟨fun h => MvPolynomial.C_injective (Fin n) L' (h.trans (map_zero MvPolynomial.C).symm),
             fun h => by rw [h, map_zero]⟩⟩
  have : ExpChar (MvPolynomial (Fin n) L') p := ExpChar.prime hp
  have hXB_eq : ∑ k : Fin n, MvPolynomial.X k * B_poly k = (MvPolynomial.X i₀) ^ p := by
    have h1 : ∑ k : Fin n, MvPolynomial.X k * B_poly k =
        ∑ j : Fin n, (MvPolynomial.C (β j) * U_poly j) ^ p := by
      simp_rw [B_poly, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep : ∑ k : Fin n, MvPolynomial.X k * (MvPolynomial.C (Q j k * (β j) ^ p) * U_poly j ^ (p - 1)) =
          (∑ k : Fin n, MvPolynomial.C (Q j k) * MvPolynomial.X k) *
            (MvPolynomial.C ((β j) ^ p) * U_poly j ^ (p - 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]; ring
      rw [hstep]
      change U_poly j * (MvPolynomial.C ((β j) ^ p) * U_poly j ^ (p - 1)) = _
      rw [mul_pow, ← map_pow, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [h1, ← sum_pow_char]
    refine congrArg (· ^ p) ?_
    simp_rw [U_poly, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin n,
        ∑ j : Fin n, MvPolynomial.C (β j) * (MvPolynomial.C (Q j k) * MvPolynomial.X k) =
          if k = i₀ then MvPolynomial.X i₀ else 0 := by
      intro k
      have h2 : ∑ j : Fin n, MvPolynomial.C (β j) * (MvPolynomial.C (Q j k) * MvPolynomial.X k) =
          MvPolynomial.C (∑ j : Fin n, β j * Q j k) * MvPolynomial.X k := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      rw [h2, hβQ k]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let C_poly : Fin n → MvPolynomial (Fin n) L' := fun k =>
    B_poly k - if k = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else 0
  have hC_hom : ∀ k : Fin n, (C_poly k).IsHomogeneous ((p - 2) + 1) := by
    intro k
    have hp_eq : p - 2 + 1 = p - 1 := by omega
    rw [hp_eq]
    refine (hB_hom k).sub ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X_pow i₀ (p - 1)
    · exact MvPolynomial.isHomogeneous_zero _ _ (p - 1)
  have hC_rel : ∑ k : Fin n, MvPolynomial.X k * C_poly k = 0 := by
    simp only [C_poly, mul_sub, Finset.sum_sub_distrib, hXB_eq]
    have h2 : ∑ k : Fin n, MvPolynomial.X k *
        (if k = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else (0 : MvPolynomial (Fin n) L')) =
        (MvPolynomial.X i₀) ^ p := by
      rw [Finset.sum_eq_single i₀]
      · simp [← pow_succ', Nat.sub_add_cancel hp.one_le]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [h2, sub_self]
  obtain ⟨F_poly, hF_hom, hF_eq⟩ := poly_koszul_syzygy n (p - 2) C_poly hC_hom hC_rel
  let fSq : Fin n → Fin n → SqZeroAlg L' m := fun i j => -evalV (F_poly i j)
  have hfSq_hom : ∀ i j, (fSq i j).IsHomog (p - 2) := fun i j =>
    (aeval_linForm_isHomog v (hF_hom i j)).neg
  let allPairs : List (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList
  obtain ⟨e2, he2_wt, he2_inv, he2_conj⟩ :=
    exists_iotaIota_list_conj (by omega : 2 ≤ p)
      (fun k => SqZeroAlg.linForm (v k))
      (fun k => evalV (B_poly k))
      fSq hfSq_hom allPairs
  let Ψ : ExtMod L' m n ≃ₗ[L'] ExtMod L' m n := e1.trans e2
  refine ⟨Ψ, fun h x hx => he2_wt h _ (he1_wt h x hx),
    fun h y hy => he1_inv h _ (he2_inv h y hy), fun x => ?_⟩
  have hconj_symm : ∀ y, Ψ (ExtMod.koszulDiff p u (fun i => (β i) ^ p) (Ψ.symm y)) =
      genDiff (fun k => SqZeroAlg.linForm (v k))
              (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) y := by
    intro y
    rw [koszulDiff_eq_genDiff]
    simp only [Ψ, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    rw [he1_conj]
    have ha_eq : (fun k => ∑ j : Fin n, P k j • SqZeroAlg.linForm (u j)) =
        fun k => SqZeroAlg.linForm (v k) := funext hlinForm_v
    have hb_eq : (fun k => ∑ j : Fin n, P⁻¹ j k • ((β j) ^ p • (SqZeroAlg.linForm (u j)) ^ (p - 1))) =
        fun k => evalV (B_poly k) := funext (fun k => (hevalV_B k).symm)
    rw [ha_eq, hb_eq, he2_conj]
    have hb_final : (fun k => evalV (B_poly k) + (allPairs.map fun q : Fin n × Fin n =>
          fSq q.1 q.2 * ((if k = q.1 then SqZeroAlg.linForm (v q.2) else 0) -
                         (if k = q.2 then SqZeroAlg.linForm (v q.1) else 0))).sum) =
        fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0 := by
      ext k T
      have hlist_sum : (allPairs.map fun q : Fin n × Fin n =>
          fSq q.1 q.2 * ((if k = q.1 then SqZeroAlg.linForm (v q.2) else 0) -
                         (if k = q.2 then SqZeroAlg.linForm (v q.1) else 0))).sum =
          -evalV (C_poly k) := by
        have hnd : allPairs.Nodup := Finset.nodup_toList _
        rw [← List.sum_toFinset _ hnd]
        have hfin : allPairs.toFinset = Finset.univ := by
          ext x; simp [allPairs]
        rw [hfin, Fintype.sum_prod_type, hF_eq k, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [fSq]
        rw [map_mul, map_sub, neg_mul]
        congr 1; congr 1; congr 1
        · split_ifs <;> simp [evalV]
        · split_ifs <;> simp [evalV]
      rw [hlist_sum]
      have hdiff : evalV (B_poly k) + -evalV (C_poly k) =
          if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0 := by
        dsimp only [C_poly]
        rw [map_sub]
        split_ifs with hk
        · subst hk; simp [evalV]
        · simp
      rw [hdiff]
    rw [hb_final]
  have := hconj_symm (Ψ x)
  rwa [Ψ.symm_apply_apply] at this

private def fiberSplitM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M : Finset (Fin m)) : Finset (Fin S.card) × Finset (Fin m') :=
  (Finset.univ.filter (fun j : Fin S.card => (eS j).1 ∈ M),
   Finset.univ.filter (fun j : Fin m' => (eI j).1 ∈ M))

private def fiberJoinM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (pM : Finset (Fin S.card) × Finset (Fin m')) : Finset (Fin m) :=
  pM.1.image (fun j => (eS j).1) ∪ pM.2.image (fun j => (eI j).1)

private lemma fiberSplitM_joinM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (pM : Finset (Fin S.card) × Finset (Fin m')) :
    fiberSplitM eS eI (fiberJoinM eS eI pM) = pM := by
  rcases pM with ⟨M1, M2⟩
  refine Prod.ext ?_ ?_
  · ext j
    simp only [fiberSplitM, fiberJoinM, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨j', hj', heq⟩ | ⟨j', _, heq⟩)
      · have : j' = j := eS.injective (Subtype.ext heq)
        rwa [← this]
      · exact absurd (heq ▸ (eS j).2) (eI j').2
    · intro hj; exact Or.inl ⟨j, hj, rfl⟩
  · ext j
    simp only [fiberSplitM, fiberJoinM, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨j', _, heq⟩ | ⟨j', hj', heq⟩)
      · exact absurd (heq ▸ (eS j').2) (eI j).2
      · have : j' = j := eI.injective (Subtype.ext heq)
        rwa [← this]
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩

private lemma fiberJoinM_splitM {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M : Finset (Fin m)) :
    fiberJoinM eS eI (fiberSplitM eS eI M) = M := by
  ext a
  simp only [fiberJoinM, fiberSplitM, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
  · intro ha
    by_cases hS_a : a ∈ S
    · left; refine ⟨eS.symm ⟨a, hS_a⟩, ?_, by simp⟩; simp [ha]
    · right; refine ⟨eI.symm ⟨a, hS_a⟩, ?_, by simp⟩; simp [ha]

private lemma fiberJoinM_card {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) :
    (fiberJoinM eS eI (M1, M2)).card = M1.card + M2.card := by
  have hdisj : Disjoint (M1.image fun j => (eS j).1) (M2.image fun j => (eI j).1) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨j2, _, heq⟩
    exact (eI j2).2 (heq ▸ (eS j1).2)
  rw [fiberJoinM, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h)),
      Finset.card_image_of_injective _ (fun a b h => eI.injective (Subtype.ext h))]

private lemma fiberJoinM_sdiff_S {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) (J1 : Finset (Fin S.card)) :
    fiberJoinM eS eI (M1, M2) \ J1.image (fun j => (eS j).1) = fiberJoinM eS eI (M1 \ J1, M2) := by
  ext a
  simp only [fiberJoinM, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hnot⟩
    · left; exact ⟨j, ⟨hj, fun hjJ => hnot ⟨j, hjJ, rfl⟩⟩, rfl⟩
    · right; exact ⟨j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨Or.inl ⟨j, hj.1, rfl⟩, fun ⟨j', hj', heq⟩ => ?_⟩
      have : j' = j := eS.injective (Subtype.ext heq)
      exact hj.2 (this ▸ hj')
    · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun ⟨j', _, heq⟩ => ?_⟩
      exact (eI j).2 (heq ▸ (eS j').2)

private lemma fiberJoinM_sdiff_I {m m' : ℕ} {S : Finset (Fin m)}
    (eS : Fin S.card ≃ {a : Fin m // a ∈ S}) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) (J2 : Finset (Fin m')) :
    fiberJoinM eS eI (M1, M2) \ J2.image (fun j => (eI j).1) = fiberJoinM eS eI (M1, M2 \ J2) := by
  ext a
  simp only [fiberJoinM, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hnot⟩
    · left; exact ⟨j, hj, rfl⟩
    · right; exact ⟨j, ⟨hj, fun hjJ => hnot ⟨j, hjJ, rfl⟩⟩, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨Or.inl ⟨j, hj, rfl⟩, fun ⟨j', _, heq⟩ => ?_⟩
      exact (eI j').2 (heq.symm ▸ (eS j).2)
    · refine ⟨Or.inr ⟨j, hj.1, rfl⟩, fun ⟨j', hj', heq⟩ => ?_⟩
      have : j' = j := eI.injective (Subtype.ext heq)
      exact hj.2 (this ▸ hj')

private def fiberSplitI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I : Finset (Fin n)) : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r)) :=
  (Finset.univ.filter (fun _ : Fin 1 => (⟨0, by omega⟩ : Fin n) ∈ I),
   Finset.univ.filter (fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n) ∈ I),
   Finset.univ.filter (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n) ∈ I))

private def fiberJoinI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (pI : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r))) : Finset (Fin n) :=
  (if (0 : Fin 1) ∈ pI.1 then {(⟨0, by omega⟩ : Fin n)} else ∅) ∪
  pI.2.1.image (fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n)) ∪
  pI.2.2.image (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n))

private lemma fiberSplitI_joinI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (pI : Finset (Fin 1) × Finset (Fin (r - 1)) × Finset (Fin (n - r))) :
    fiberSplitI hr_pos hr_le (fiberJoinI hr_pos hr_le pI) = pI := by
  rcases pI with ⟨I1, I2, I3⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [fiberSplitI, fiberJoinI, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j, _, heq⟩) | ⟨j, _, heq⟩)
      · split_ifs at h1 with h0
        · exact h0
        · simp at h1
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro h0; left; left; simp [h0]
  · ext j
    simp only [fiberSplitI, fiberJoinI, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j', hj', heq⟩) | ⟨j', _, heq⟩)
      · split_ifs at h1 with h0
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · simp at h1
      · have : j' = j := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [← this]
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro hj; left; right; exact ⟨j, hj, rfl⟩
  · ext j
    simp only [fiberSplitI, fiberJoinI, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨j', _, heq⟩) | ⟨j', hj', heq⟩)
      · split_ifs at h1 with h0
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · simp at h1
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have : j' = j := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [← this]
    · intro hj; right; exact ⟨j, hj, rfl⟩

private lemma fiberJoinI_splitI {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I : Finset (Fin n)) :
    fiberJoinI hr_pos hr_le (fiberSplitI hr_pos hr_le I) = I := by
  ext k
  simp only [fiberJoinI, fiberSplitI, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · split_ifs at h1 with h0
      · rw [Finset.mem_singleton.mp h1]; exact h0
      · simp at h1
    · exact hj
    · exact hj
  · intro hk
    by_cases h0 : (k : ℕ) = 0
    · left; left
      have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hkeq] at hk ⊢; simp [hk]
    · by_cases hlt : (k : ℕ) < r
      · left; right
        refine ⟨⟨(k : ℕ) - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : (⟨1 + ((k : ℕ) - 1), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [this]
      · right
        refine ⟨⟨(k : ℕ) - r, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        have : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [this]

private lemma fiberJoinI_card {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I1 : Finset (Fin 1)) (I2 : Finset (Fin (r - 1))) (I3 : Finset (Fin (n - r))) :
    (fiberJoinI hr_pos hr_le (I1, I2, I3)).card = I1.card + I2.card + I3.card := by
  have h1 : (if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅).card = I1.card := by
    by_cases h0 : (0 : Fin 1) ∈ I1
    · have hI1 : I1 = {0} := by
        ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [ite_eq_left h0, hI1]; simp
    · have hI1 : I1 = ∅ := by
        ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [ite_eq_right h0, hI1]; simp
  have hd12 : Disjoint (if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅)
      (I2.image fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha2 with ⟨j, _, rfl⟩
    split_ifs at ha1 with h0
    · have := congrArg Fin.val (Finset.mem_singleton.mp ha1); dsimp at this; omega
    · simp at ha1
  have hd123 : Disjoint ((if (0 : Fin 1) ∈ I1 then ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) else ∅) ∪
      I2.image fun j : Fin (r - 1) => (⟨1 + (j : ℕ), by omega⟩ : Fin n))
      (I3.image fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) := by
    rw [Finset.disjoint_left]
    intro a ha12 ha3
    rcases Finset.mem_image.mp ha3 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp ha12 with ha1 | ha2
    · split_ifs at ha1 with h0
      · have := congrArg Fin.val (Finset.mem_singleton.mp ha1); dsimp at this; omega
      · simp at ha1
    · rcases Finset.mem_image.mp ha2 with ⟨j', _, heq⟩
      have := congrArg Fin.val heq; dsimp at this; omega
  rw [fiberJoinI, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, h1,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]

private lemma fiberJoinI_insert_zero {n r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (I1 : Finset (Fin 1)) (I2 : Finset (Fin (r - 1))) (I3 : Finset (Fin (n - r))) :
    insert (⟨0, by omega⟩ : Fin n) (fiberJoinI hr_pos hr_le (I1, I2, I3)) =
      fiberJoinI hr_pos hr_le (insert 0 I1, I2, I3) := by
  have h0ins : (0 : Fin 1) ∈ insert 0 I1 := Finset.mem_insert_self 0 I1
  dsimp only [fiberJoinI]
  rw [ite_eq_left h0ins]
  by_cases h0 : (0 : Fin 1) ∈ I1
  · rw [ite_eq_left h0]
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | ((rfl | h) | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
  · rw [ite_eq_right h0, Finset.empty_union]
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | (h | h))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- Step 5 of Lemma 6: leading differential `D_0` has vanishing cohomology below `|S| + b'`
    via identification with the 3-fold tensor product and Künneth homotopy. -/
private lemma leading_diff_cohomVanishes {p m n m' r : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (hr_pos : 1 ≤ r) (hr_le : r ≤ n)
    (S : Finset (Fin m))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v : Fin n → Fin m → L')
    (u' : Fin (n - r) → Fin m' → L')
    (hS_supp : ∀ a : Fin m, a ∈ S ↔ v ⟨0, by omega⟩ a ≠ 0)
    (hv_W : ∀ k : Fin n, (k : ℕ) < r → ∀ a, a ∉ S → v k a = 0)
    (hv_proj : ∀ k : Fin (n - r), ∀ j : Fin m', v ⟨r + (k : ℕ), by omega⟩ (eI j).1 = u' k j)
    (b' : ℤ)
    (hC0 : ∀ h < b', CohomVanishes p (ExtMod.koszulDiff p u' (fun _ => (0 : L'))) h) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
    let D_0 : ExtMod L' m n →ₗ[L'] ExtMod L' m n :=
      ExtMod.mulALin (SqZeroAlg.linForm (v i₀)) ∘ₗ ExtMod.eps i₀ +
      ExtMod.mulALin ((SqZeroAlg.linForm (v i₀)) ^ (p - 1)) ∘ₗ ExtMod.iota i₀ +
      ∑ k : Fin n, if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0
    ∀ h < (S.card : ℤ) + b', CohomVanishes p D_0 h := by
  intro i₀ v_out D_0
  let Lvec : Fin m → L' := v i₀
  have hLvec_zero_out : ∀ a, a ∉ S → Lvec a = 0 := fun a ha => by
    by_contra hne; exact ha ((hS_supp a).mpr hne)
  have hv_out_lt : ∀ k : Fin n, (k : ℕ) < r → v_out k = 0 := by
    intro k hk; ext a; simp only [v_out, Pi.zero_apply]
    split_ifs with ha
    · rfl
    · exact hv_W k hk a ha
  let eS : Fin S.card ≃ {a : Fin m // a ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let vS : Fin S.card → L' := fun j => Lvec (eS j).1
  have hvS : ∀ j : Fin S.card, vS j ≠ 0 := fun j => (hS_supp (eS j).1).mp (eS j).2
  let C_one : GradedComp L' p (Finset (Fin S.card) × Finset (Fin 1)) :=
    extModGradedComp hp (fun (_ : Fin 1) => vS) (fun _ => (1 : L'))
  let C_mid : GradedComp L' p (Finset (Fin (r - 1))) := zeroDiffGradedComp p (r - 1)
  let C_zero : GradedComp L' p (Finset (Fin m') × Finset (Fin (n - r))) :=
    extModGradedComp hp u' (fun _ => (0 : L'))
  let C_tot := tensorComp C_one (tensorComp C_mid C_zero)
  let splitM := fiberSplitM eS eI
  let joinM := fiberJoinM eS eI
  have hsplit_join_M : ∀ pM, splitM (joinM pM) = pM := fiberSplitM_joinM eS eI
  have hjoin_split_M : ∀ M, joinM (splitM M) = M := fiberJoinM_splitM eS eI
  let splitI := fiberSplitI hr_pos hr_le
  let joinI := fiberJoinI hr_pos hr_le
  have hsplit_join_I : ∀ pI, splitI (joinI pI) = pI := fiberSplitI_joinI hr_pos hr_le
  have hjoin_split_I : ∀ I, joinI (splitI I) = I := fiberJoinI_splitI hr_pos hr_le
  let idxEquiv : (Finset (Fin m) × Finset (Fin n)) ≃
      ((Finset (Fin S.card) × Finset (Fin 1)) ×
       (Finset (Fin (r - 1)) × (Finset (Fin m') × Finset (Fin (n - r))))) :=
    { toFun := fun q => (((splitM q.1).1, (splitI q.2).1),
                         ((splitI q.2).2.1, ((splitM q.1).2, (splitI q.2).2.2)))
      invFun := fun t => (joinM (t.1.1, t.2.2.1), joinI (t.1.2, t.2.1, t.2.2.2))
      left_inv := fun ⟨M, I⟩ => Prod.ext (hjoin_split_M M) (hjoin_split_I I)
      right_inv := fun ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩ => by
        have hM := hsplit_join_M (M1, M2)
        have hI := hsplit_join_I (I1, I2, I3)
        simp only [hM, hI] }
  have hcard_joinM : ∀ M1 M2, (joinM (M1, M2)).card = M1.card + M2.card := fiberJoinM_card eS eI
  have hcard_joinI : ∀ I1 I2 I3, (joinI (I1, I2, I3)).card = I1.card + I2.card + I3.card :=
    fiberJoinI_card hr_pos hr_le
  have hwt_idx : ∀ q, C_tot.wt (idxEquiv q) = ExtMod.elemWeight p q.1 q.2 := by
    intro ⟨M, I⟩
    have hM := hcard_joinM (splitM M).1 (splitM M).2
    rw [hjoin_split_M M] at hM
    have hI := hcard_joinI (splitI I).1 (splitI I).2.1 (splitI I).2.2
    rw [hjoin_split_I I] at hI
    change ExtMod.elemWeight p (splitM M).1 (splitI I).1 +
      (((p : ℤ) - 2) * ((splitI I).2.1.card : ℤ) +
        ExtMod.elemWeight p (splitM M).2 (splitI I).2.2) = ExtMod.elemWeight p M I
    unfold ExtMod.elemWeight
    rw [hM, hI]; push_cast; ring
  let T_eq : ExtMod L' m n ≃ₗ[L']
      (((Finset (Fin S.card) × Finset (Fin 1)) ×
        (Finset (Fin (r - 1)) × (Finset (Fin m') × Finset (Fin (n - r))))) → L') :=
    LinearEquiv.funCongrLeft L' L' idxEquiv.symm
  have hjoinM_sdiff_S : ∀ M1 M2 J1, J1 ⊆ M1 →
      joinM (M1, M2) \ J1.image (fun j => (eS j).1) = joinM (M1 \ J1, M2) :=
    fun M1 M2 J1 _ => fiberJoinM_sdiff_S eS eI M1 M2 J1
  have hjoinM_sdiff_I : ∀ M1 M2 J2, J2 ⊆ M2 →
      joinM (M1, M2) \ J2.image (fun j => (eI j).1) = joinM (M1, M2 \ J2) :=
    fun M1 M2 J2 _ => fiberJoinM_sdiff_I eS eI M1 M2 J2
  have hTeq_conj : ∀ x : ExtMod L' m n, T_eq (D_0 x) = C_tot.d (T_eq x) := by
    intro x
    ext ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩
    let M := joinM (M1, M2)
    let I := joinI (I1, I2, I3)
    have hTeq_apply : ∀ (y : ExtMod L' m n) M1' I1' I2' M2' I3',
        T_eq y ((M1', I1'), (I2', (M2', I3'))) = y (joinM (M1', M2'), joinI (I1', I2', I3')) :=
      fun _ _ _ _ _ _ => rfl
    rw [hTeq_apply]
    have hRHS : C_tot.d (T_eq x) ((M1, I1), (I2, (M2, I3))) =
        (ExtMod.mulA (SqZeroAlg.linForm vS) (ExtMod.eps 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1) +
         ExtMod.mulA ((SqZeroAlg.linForm vS) ^ (p - 1)) (ExtMod.iota 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1)) +
        (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
          ∑ k : Fin (n - r),
            ExtMod.mulA (SqZeroAlg.linForm (u' k)) (ExtMod.eps k (fun p => T_eq x ((M1, I1), (I2, p)))) (M2, I3) := by
      change C_one.d (fun p => T_eq x (p, (I2, (M2, I3)))) (M1, I1) +
        (bSign (C_one.par (M1, I1)) : L') *
          (0 + (bSign (C_mid.par I2) : L') * C_zero.d (fun p => T_eq x ((M1, I1), (I2, p))) (M2, I3)) = _
      rw [zero_add, ← mul_assoc]
      congr 1
      · dsimp only [C_one, extModGradedComp]
        rw [ExtMod.koszulDiff_apply]
        simp
      · congr 1
        dsimp only [C_zero, extModGradedComp]
        rw [ExtMod.koszulDiff_apply]
        simp [Finset.sum_apply]
    rw [hRHS]
    have hLHS : D_0 x (M, I) =
        (ExtMod.mulA (SqZeroAlg.linForm Lvec) (ExtMod.eps i₀ x) (M, I) +
         ExtMod.mulA ((SqZeroAlg.linForm Lvec) ^ (p - 1)) (ExtMod.iota i₀ x) (M, I)) +
        ∑ k : Fin (n - r),
          ExtMod.mulA (SqZeroAlg.linForm (v_out ⟨r + (k : ℕ), by omega⟩))
            (ExtMod.eps ⟨r + (k : ℕ), by omega⟩ x) (M, I) := by
      dsimp only [D_0]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        ExtMod.mulALin_apply, Pi.add_apply, Finset.sum_apply]
      congr 1
      have hterm0 : ∀ k : Fin n, (k : ℕ) < r →
          (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x (M, I) = 0 := by
        intro k hk
        split_ifs
        · change ExtMod.mulA (SqZeroAlg.linForm (v_out k)) (ExtMod.eps k x) (M, I) = 0
          rw [hv_out_lt k hk]
          have h0 : SqZeroAlg.linForm (0 : Fin m → L') = 0 := by
            ext T; simp [SqZeroAlg.linForm_coeff]
          rw [h0, ExtMod.mulA_zero_left]; rfl
        · rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < r)]
      rw [Finset.sum_eq_zero (fun k hk => hterm0 k (Finset.mem_filter.mp hk).2), zero_add]
      symm
      refine Finset.sum_nbij
        (fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro a _ b _ hab
        ext; have := congrArg Fin.val hab; dsimp at this; omega
      · intro k hk
        have hge := (Finset.mem_filter.mp hk).2
        exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hne : (⟨r + (j : ℕ), by omega⟩ : Fin n) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp [i₀] at this; omega
        rw [ite_eq_left hne]; rfl
    rw [hLHS]
    have hLvec_pow_match : ∀ (d : ℕ) (g : Finset (Fin m) → L'),
        ∑ J ∈ M.powerset, ((SqZeroAlg.linForm Lvec) ^ d).coeff J * g (M \ J) =
        ∑ J1 ∈ M1.powerset, ((SqZeroAlg.linForm vS) ^ d).coeff J1 * g (joinM (M1 \ J1, M2)) := by
      intro d g
      have hsub : M1.powerset.image (fun J1 => J1.image fun j => (eS j).1) ⊆ M.powerset := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨J1, hJ1, rfl⟩
        rw [Finset.mem_powerset] at hJ1 ⊢
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hJ1 hj, rfl⟩)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J1 hJ1 => ?_
          rw [hjoinM_sdiff_S M1 M2 J1 (Finset.mem_powerset.mp hJ1)]
          congr 1
          rw [SqZeroAlg.linForm_pow_coeff, SqZeroAlg.linForm_pow_coeff]
          have hinj : Function.Injective (fun j : Fin S.card => (eS j).1) :=
            fun a b h => eS.injective (Subtype.ext h)
          rw [Finset.card_image_of_injective _ hinj, Finset.prod_image (fun a _ b _ h => hinj h)]
        · intro A _ B _ hAB
          dsimp only at hAB
          ext j
          have hmem : (eS j).1 ∈ A.image (fun j => (eS j).1) ↔ (eS j).1 ∈ B.image (fun j => (eS j).1) := by
            rw [hAB]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hj
            rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eS.injective (Subtype.ext heq)]
          · intro hj
            rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eS.injective (Subtype.ext heq)]
      · intro J hJ hnot
        rw [SqZeroAlg.linForm_pow_coeff]
        split_ifs with hcard
        · by_cases hJS : ∀ a ∈ J, a ∈ S
          · exfalso
            let J1 : Finset (Fin S.card) := Finset.univ.filter (fun j => (eS j).1 ∈ J)
            have hJ1_sub : J1 ⊆ M1 := by
              intro j hj
              have hJM : (eS j).1 ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_filter.mp hj).2
              have hsp := hsplit_join_M (M1, M2)
              have hj1 : j ∈ (splitM M).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hJM⟩
              simpa [M, hsp] using hj1
            have hJeq : J1.image (fun j => (eS j).1) = J := by
              ext a
              simp only [Finset.mem_image, J1, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro ha; exact ⟨eS.symm ⟨a, hJS a ha⟩, by simp [ha], by simp⟩
            exact hnot (Finset.mem_image.mpr ⟨J1, Finset.mem_powerset.mpr hJ1_sub, hJeq⟩)
          · push Not at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_zero_out a haS), mul_zero, zero_mul]
        · rw [zero_mul]
    have hsign_i0 : ExtMod.extSign i₀ I = 1 := by
      unfold ExtMod.extSign
      have : I.filter (· < i₀) = ∅ := by ext k; simp [i₀, Fin.lt_def]
      rw [this, Finset.card_empty, pow_zero]
    have hsign_0 : ExtMod.extSign (0 : Fin 1) I1 = 1 := by
      unfold ExtMod.extSign
      have : I1.filter (· < (0 : Fin 1)) = ∅ := by ext k; simp
      rw [this, Finset.card_empty, pow_zero]
    have hi0_mem : i₀ ∈ I ↔ (0 : Fin 1) ∈ I1 := by
      have hsp := congrArg Prod.fst (hsplit_join_I (I1, I2, I3))
      change (Finset.univ.filter fun _ : Fin 1 => i₀ ∈ I) = I1 at hsp
      have h0 := Finset.ext_iff.mp hsp 0
      rw [Finset.mem_filter] at h0
      exact ⟨fun h => h0.mp ⟨Finset.mem_univ 0, h⟩, fun h => (h0.mpr h).2⟩
    have hi0_erase : I.erase i₀ = joinI (I1.erase 0, I2, I3) := by
      ext k
      simp only [I, joinI, fiberJoinI, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, (h1 | h2) | h3⟩
        · split_ifs at h1 with h0
          · exact absurd (Finset.mem_singleton.mp h1) hne
          · simp at h1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
        · simp at h1
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega,
            Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega,
            Or.inr ⟨j, hj, rfl⟩⟩
    have hi0_insert : insert i₀ I = joinI (insert 0 I1, I2, I3) :=
      fiberJoinI_insert_zero hr_pos hr_le I1 I2 I3
    congr 1
    · congr 1
      · simp only [ExtMod.mulA_apply]
        have h1 := hLvec_pow_match 1 (fun M' => ExtMod.eps i₀ x (M', I))
        simp only [pow_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        congr 1
        simp only [ExtMod.eps_apply, hsign_i0, hsign_0, Int.cast_one, one_mul, hi0_mem, hi0_erase]
        rfl
      · simp only [ExtMod.mulA_apply]
        rw [hLvec_pow_match (p - 1) (fun M' => ExtMod.iota i₀ x (M', I))]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        congr 1
        simp only [ExtMod.iota_apply, hsign_i0, hsign_0, Int.cast_one, one_mul, hi0_mem, hi0_insert]
        rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      let kf : Fin n := ⟨r + (k : ℕ), by omega⟩
      have hkf_mem : kf ∈ I ↔ k ∈ I3 := by
        have hsp := congrArg (fun t => t.2.2) (hsplit_join_I (I1, I2, I3))
        change (Finset.univ.filter fun j : Fin (n - r) => (⟨r + (j : ℕ), by omega⟩ : Fin n) ∈ I) = I3 at hsp
        have := Finset.ext_iff.mp hsp k
        simpa [kf] using this
      have hkf_erase : I.erase kf = joinI (I1, I2, I3.erase k) := by
        ext a
        simp only [I, joinI, fiberJoinI, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hne, (h1 | h2) | ⟨j, hj, rfl⟩⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · right
            refine ⟨j, ⟨fun hjk => hne (by subst hjk; rfl), hj⟩, rfl⟩
        · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · refine ⟨?_, Or.inl (Or.inl h1)⟩
            split_ifs at h1 with h0
            · intro heq; rw [Finset.mem_singleton.mp h1] at heq
              have := congrArg Fin.val heq; dsimp [kf] at this; omega
            · simp at h1
          · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [kf] at this; omega,
              Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
          · exact ⟨fun heq => hj.1 (Fin.ext (by have := congrArg Fin.val heq; dsimp [kf] at this; omega)),
              Or.inr ⟨j, hj.2, rfl⟩⟩
      have hsign_kf : (ExtMod.extSign kf I : L') =
          (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
            (ExtMod.extSign k I3 : L') := by
        have hfilt : I.filter (· < kf) = joinI (I1, I2, I3.filter (· < k)) := by
          ext a
          simp only [I, joinI, fiberJoinI, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨((h1 | h2) | ⟨j, hj, rfl⟩), hlt⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · right
              refine ⟨j, ⟨hj, ?_⟩, rfl⟩
              rw [Fin.lt_def] at hlt ⊢; dsimp [kf] at hlt; omega
          · rintro ((h1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
            · refine ⟨Or.inl (Or.inl h1), ?_⟩
              split_ifs at h1 with h0
              · rw [Finset.mem_singleton.mp h1, Fin.lt_def]; dsimp [kf]; omega
              · simp at h1
            · refine ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), ?_⟩
              rw [Fin.lt_def]; dsimp [kf]; omega
            · refine ⟨Or.inr ⟨j, hj.1, rfl⟩, ?_⟩
              have hjk := hj.2
              rw [Fin.lt_def] at hjk ⊢; dsimp [kf]; omega
        have hcard : (I.filter (· < kf)).card = I1.card + I2.card + (I3.filter (· < k)).card := by
          rw [hfilt, hcard_joinI]
        have hbSign_pow : ∀ d : ℕ, ((-1 : L') ^ d) = (bSign (decide (d % 2 = 1)) : L') := by
          intro d
          rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hmod : d % 2 = 0 := by omega
            simp only [bSign, hmod, show ¬(0 = 1) by decide, decide_false]
            rw [ht, ← two_mul, pow_mul]; norm_num
          · have hmod : d % 2 = 1 := by omega
            simp only [bSign, hmod, decide_true, ite_true]
            rw [ht, pow_succ, pow_mul]; norm_num
        unfold ExtMod.extSign
        rw [hcard, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one,
            pow_add, pow_add, hbSign_pow I1.card, hbSign_pow I2.card]
      simp only [ExtMod.mulA_apply, Finset.mul_sum]
      have hsub : M2.powerset.image (fun J2 => J2.image fun j => (eI j).1) ⊆ M.powerset := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨J2, hJ2, rfl⟩
        rw [Finset.mem_powerset] at hJ2 ⊢
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hJ2 hj, rfl⟩)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J2 hJ2 => ?_
          rw [hjoinM_sdiff_I M1 M2 J2 (Finset.mem_powerset.mp hJ2)]
          have hcoeff_eq : (SqZeroAlg.linForm (v_out kf)).coeff (J2.image fun j => (eI j).1) =
              (SqZeroAlg.linForm (u' k)).coeff J2 := by
            have hinj : Function.Injective (fun j : Fin m' => (eI j).1) :=
              fun a b h => eI.injective (Subtype.ext h)
            by_cases h1 : J2.card = 1
            · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
              simp only [Finset.image_singleton, SqZeroAlg.linForm_coeff_singleton, v_out,
                ite_eq_right (eI l).2]
              exact hv_proj k l
            · have h1' : (J2.image fun j => (eI j).1).card ≠ 1 := by
                rwa [Finset.card_image_of_injective _ hinj]
              rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ h1',
                  SqZeroAlg.linForm_coeff_of_card_ne_one _ h1]
          rw [hcoeff_eq]
          dsimp only [kf] at hkf_mem hkf_erase hsign_kf
          simp only [ExtMod.eps_apply, hkf_mem, hkf_erase, hsign_kf]
          split_ifs
          · change (SqZeroAlg.linForm (u' k)).coeff J2 *
              ((bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
                (ExtMod.extSign k I3 : L') * x (joinM (M1, M2 \ J2), joinI (I1, I2, I3.erase k))) =
              (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
              ((SqZeroAlg.linForm (u' k)).coeff J2 *
                ((ExtMod.extSign k I3 : L') * x (joinM (M1, M2 \ J2), joinI (I1, I2, I3.erase k))))
            ring
          · ring
        · intro A _ B _ hAB
          dsimp only at hAB
          ext j
          have hmem : (eI j).1 ∈ A.image (fun j => (eI j).1) ↔ (eI j).1 ∈ B.image (fun j => (eI j).1) := by
            rw [hAB]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hj
            rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eI.injective (Subtype.ext heq)]
          · intro hj
            rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
            rwa [← eI.injective (Subtype.ext heq)]
      · intro J hJ hnot
        by_cases hcard : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
          rw [SqZeroAlg.linForm_coeff_singleton]
          by_cases haS : a ∈ S
          · simp [v_out, haS]
          · exfalso
            let l : Fin m' := eI.symm ⟨a, haS⟩
            have hlM2 : ({l} : Finset (Fin m')) ⊆ M2 := by
              rw [Finset.singleton_subset_iff]
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hsp := hsplit_join_M (M1, M2)
              have hl2 : l ∈ (splitM M).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ l, by simpa [l] using haM⟩
              simpa [M, hsp] using hl2
            have himg : ({l} : Finset (Fin m')).image (fun j => (eI j).1) = {a} := by
              simp [l]
            exact hnot (Finset.mem_image.mpr ⟨{l}, Finset.mem_powerset.mpr hlM2, himg⟩)
        · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hcard, zero_mul]
  have hC1_van : ∀ h' < (S.card : ℤ), C_one.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      lemma5_one_direction hp hp2 vS hvS h' hh' x ⟨fun M I hne => hx_wt (M, I) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M, I⟩ hne => hy_wt M I hne, hy_eq⟩
  have hC2_van : ∀ h' < (0 : ℤ), C_mid.Vanishes h' := zeroDiffGradedComp_vanishes hp2
  have hC3_van : ∀ h' < b', C_zero.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ :=
      hC0 h' hh' x ⟨fun M I hne => hx_wt (M, I) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M, I⟩ hne => hy_wt M I hne, hy_eq⟩
  have hC23_van : ∀ h' < (0 : ℤ) + b', (tensorComp C_mid C_zero).Vanishes h' :=
    tensorComp_vanishes C_mid C_zero 0 b' hC2_van hC3_van
  have hCtot_van : ∀ h' < (S.card : ℤ) + ((0 : ℤ) + b'), C_tot.Vanishes h' :=
    tensorComp_vanishes C_one (tensorComp C_mid C_zero) (S.card : ℤ) (0 + b') hC1_van hC23_van
  intro h hh x ⟨hx_wt, hx_cyc⟩
  have hTx_wt : ∀ t, C_tot.wt t ≠ h → T_eq x t = 0 := by
    intro t ht
    change x (idxEquiv.symm t) = 0
    apply hx_wt (idxEquiv.symm t).1 (idxEquiv.symm t).2
    rw [← hwt_idx (idxEquiv.symm t), idxEquiv.apply_symm_apply]
    exact ht
  have hTx_cyc : C_tot.d (T_eq x) = 0 := by
    rw [← hTeq_conj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hCtot_van h (by omega) (T_eq x) hTx_wt hTx_cyc
  refine ⟨T_eq.symm y, ?_, ?_⟩
  · intro M I hne
    change y (idxEquiv (M, I)) = 0
    apply hy_wt (idxEquiv (M, I))
    rw [hwt_idx (M, I)]
    exact hne
  · apply T_eq.injective
    rw [hTeq_conj, T_eq.apply_symm_apply, hy_eq]

/-- Step 6 of Lemma 6: filtration climbing from `D_0` to `D_std = D_0 + D_+`. -/
private lemma filtration_climbing_vanishes {p m n : ℕ}
    (hp2 : 2 < p)
    (S : Finset (Fin m)) (i₀ : Fin n)
    (v : Fin n → Fin m → L')
    (hLvec_out : ∀ a, a ∉ S → v i₀ a = 0)
    (hDstd_sq : ∀ y : ExtMod L' m n,
      genDiff (fun k => SqZeroAlg.linForm (v k))
              (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0)
        (genDiff (fun k => SqZeroAlg.linForm (v k))
                 (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) y) = 0)
    (hDstd_wt : ∀ h' (y : ExtMod L' m n), ExtMod.IsWeight p h' y →
      ExtMod.IsWeight p (h' + (p : ℤ))
        (genDiff (fun k => SqZeroAlg.linForm (v k))
                 (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) y))
    {h : ℤ}
    (hD0_van :
      let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
      let D_0 : ExtMod L' m n →ₗ[L'] ExtMod L' m n :=
        ExtMod.mulALin (SqZeroAlg.linForm (v i₀)) ∘ₗ ExtMod.eps i₀ +
        ExtMod.mulALin ((SqZeroAlg.linForm (v i₀)) ^ (p - 1)) ∘ₗ ExtMod.iota i₀ +
        ∑ k : Fin n, if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0
      CohomVanishes p D_0 h) :
    CohomVanishes p
      (genDiff (fun k => SqZeroAlg.linForm (v k))
               (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0)) h := by
  let Lvec : Fin m → L' := v i₀
  have hLvec_out' : ∀ a, a ∉ S → Lvec a = 0 := hLvec_out
  let v_in : Fin n → Fin m → L' := fun k a => if a ∈ S then v k a else 0
  let v_out : Fin n → Fin m → L' := fun k a => if a ∈ S then 0 else v k a
  let D_std : ExtMod L' m n →ₗ[L'] ExtMod L' m n :=
    genDiff (fun k => SqZeroAlg.linForm (v k))
            (fun k => if k = i₀ then (SqZeroAlg.linForm Lvec) ^ (p - 1) else 0)
  let D_0 : ExtMod L' m n →ₗ[L'] ExtMod L' m n :=
    ExtMod.mulALin (SqZeroAlg.linForm Lvec) ∘ₗ ExtMod.eps i₀ +
    ExtMod.mulALin ((SqZeroAlg.linForm Lvec) ^ (p - 1)) ∘ₗ ExtMod.iota i₀ +
    ∑ k : Fin n, if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0
  let D_plus : ExtMod L' m n →ₗ[L'] ExtMod L' m n :=
    ∑ k : Fin n, if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_in k)) ∘ₗ ExtMod.eps k else 0
  have hv_split : ∀ k : Fin n, SqZeroAlg.linForm (v k) =
      SqZeroAlg.linForm (v_out k) + SqZeroAlg.linForm (v_in k) := by
    intro k
    rw [← SqZeroAlg.linForm_add]
    congr 1; ext a; simp only [Pi.add_apply, v_out, v_in]; split_ifs <;> simp
  have hD_std_split : D_std = D_0 + D_plus := by
    refine LinearMap.ext fun x => ?_
    dsimp only [D_std, D_0, D_plus]
    rw [genDiff_apply]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      ExtMod.mulALin_apply]
    have hsplit : ∀ k : Fin n,
        ExtMod.mulA (SqZeroAlg.linForm (v k)) (ExtMod.eps k x) +
          ExtMod.mulA (if k = i₀ then (SqZeroAlg.linForm Lvec) ^ (p - 1) else 0) (ExtMod.iota k x) =
        (if k = i₀ then ExtMod.mulA (SqZeroAlg.linForm Lvec) (ExtMod.eps i₀ x) +
          ExtMod.mulA ((SqZeroAlg.linForm Lvec) ^ (p - 1)) (ExtMod.iota i₀ x) else 0) +
        (if k ≠ i₀ then ExtMod.mulA (SqZeroAlg.linForm (v_out k)) (ExtMod.eps k x) else 0) +
        (if k ≠ i₀ then ExtMod.mulA (SqZeroAlg.linForm (v_in k)) (ExtMod.eps k x) else 0) := by
      intro k
      by_cases hk : k = i₀
      · subst hk; simp [Lvec]
      · simp only [hk, ite_false, ne_eq, not_false_eq_true, ite_true, zero_add,
          ExtMod.mulA_zero_left, add_zero, hv_split k, ExtMod.mulA_add_left]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum1 : (∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x) =
        ∑ k : Fin n, if k ≠ i₀ then ExtMod.mulA (SqZeroAlg.linForm (v_out k)) (ExtMod.eps k x) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    have hsum2 : (∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_in k)) ∘ₗ ExtMod.eps k else 0) x) =
        ∑ k : Fin n, if k ≠ i₀ then ExtMod.mulA (SqZeroAlg.linForm (v_in k)) (ExtMod.eps k x) else 0 := by
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    rw [hsum1, hsum2]
  have hD0_filProj : ∀ (f : ℤ) (x : ExtMod L' m n),
      filProj (L' := L') p S i₀ (f + (p : ℤ)) (D_0 x) = D_0 (filProj (L' := L') p S i₀ f x) := by
    intro f x
    ext ⟨M, I⟩
    rw [filProj_apply]
    dsimp only [D_0]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      ExtMod.mulALin_apply, Pi.add_apply, Finset.sum_apply]
    have h1 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          ExtMod.mulA (SqZeroAlg.linForm Lvec) (ExtMod.eps i₀ x) (M, I) else 0) =
        ExtMod.mulA (SqZeroAlg.linForm Lvec) (ExtMod.eps i₀ (filProj (L' := L') p S i₀ f x)) (M, I) := by
      simp only [ExtMod.mulA_apply, ExtMod.eps_apply, filProj_apply]
      by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
      · rw [ite_eq_left hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        by_cases hJ1 : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
          rw [SqZeroAlg.linForm_coeff_singleton]
          by_cases haS : a ∈ S
          · split_ifs with hi hdeg
            · rfl
            · exfalso; apply hdeg
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
                ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
              have hcard_cap : ((M \ {a}) ∩ S).card + 1 = (M ∩ S).card := by
                rw [hcap]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
              have herase : (I.erase i₀).erase i₀ = I.erase i₀ := Finset.erase_idem
              have hnot : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
              unfold filDeg at hf ⊢
              rw [ite_eq_left hi] at hf
              rw [ite_eq_right hnot, herase]
              omega
            · rfl
          · rw [hLvec_out' a haS, zero_mul, zero_mul]
        · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hJ1, zero_mul, zero_mul]
      · rw [ite_eq_right hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        by_cases hJ1 : J.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
          rw [SqZeroAlg.linForm_coeff_singleton]
          by_cases haS : a ∈ S
          · split_ifs with hi hdeg
            · exfalso; apply hf
              have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
              have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
                ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
              have hcard_cap : ((M \ {a}) ∩ S).card + 1 = (M ∩ S).card := by
                rw [hcap]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
              have herase : (I.erase i₀).erase i₀ = I.erase i₀ := Finset.erase_idem
              have hnot : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
              unfold filDeg at hdeg ⊢
              rw [ite_eq_right hnot, herase] at hdeg
              rw [ite_eq_left hi]
              omega
            · simp
            · simp
          · rw [hLvec_out' a haS, zero_mul]
        · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hJ1, zero_mul]
    have h2 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          ExtMod.mulA ((SqZeroAlg.linForm Lvec) ^ (p - 1)) (ExtMod.iota i₀ x) (M, I) else 0) =
        ExtMod.mulA ((SqZeroAlg.linForm Lvec) ^ (p - 1)) (ExtMod.iota i₀ (filProj (L' := L') p S i₀ f x)) (M, I) := by
      simp only [ExtMod.mulA_apply, ExtMod.iota_apply, filProj_apply]
      have hfil_shift : ∀ J ∈ M.powerset, J.card = p - 1 → J ⊆ S → i₀ ∉ I →
          filDeg p S i₀ (M \ J) (insert i₀ I) + (p : ℤ) = filDeg p S i₀ M I := by
        intro J hJ hJcard hJS hi
        have hJsubM : J ⊆ M := Finset.mem_powerset.mp hJ
        have hJsubCap : J ⊆ M ∩ S := Finset.subset_inter hJsubM hJS
        have hcap : (M \ J) ∩ S = (M ∩ S) \ J := by
          ext b; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hcard_cap : ((M \ J) ∩ S).card + J.card = (M ∩ S).card := by
          rw [hcap]; exact Finset.card_sdiff_add_card_eq_card hJsubCap
        have hins : i₀ ∈ insert i₀ I := Finset.mem_insert_self i₀ I
        have herase : (insert i₀ I).erase i₀ = I.erase i₀ := by
          rw [Finset.erase_insert hi, Finset.erase_eq_of_notMem hi]
        unfold filDeg
        rw [ite_eq_left hins, ite_eq_right hi, herase]
        omega
      by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
      · rw [ite_eq_left hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [SqZeroAlg.linForm_pow_coeff]
        by_cases hJcard : J.card = p - 1
        · rw [ite_eq_left hJcard]
          by_cases hJS : J ⊆ S
          · by_cases hi : i₀ ∉ I
            · rw [ite_eq_left hi, ite_eq_left hi]
              have hdeg : filDeg p S i₀ (M \ J) (insert i₀ I) = f := by
                have := hfil_shift J hJ hJcard hJS hi
                omega
              rw [ite_eq_left hdeg]
            · rw [ite_eq_right hi, ite_eq_right hi]
          · rw [Finset.not_subset] at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_out' a haS), mul_zero, zero_mul, zero_mul]
        · rw [ite_eq_right hJcard, zero_mul, zero_mul]
      · rw [ite_eq_right hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [SqZeroAlg.linForm_pow_coeff]
        by_cases hJcard : J.card = p - 1
        · rw [ite_eq_left hJcard]
          by_cases hJS : J ⊆ S
          · by_cases hi : i₀ ∉ I
            · rw [ite_eq_left hi]
              have hdeg : filDeg p S i₀ (M \ J) (insert i₀ I) ≠ f := by
                intro heq; apply hf
                have := hfil_shift J hJ hJcard hJS hi
                omega
              rw [ite_eq_right hdeg, mul_zero, mul_zero]
            · rw [ite_eq_right hi, mul_zero]
          · rw [Finset.not_subset] at hJS
            obtain ⟨a, haJ, haS⟩ := hJS
            rw [Finset.prod_eq_zero haJ (hLvec_out' a haS), mul_zero, zero_mul]
        · rw [ite_eq_right hJcard, zero_mul]
    have h3 : (if filDeg p S i₀ M I = f + (p : ℤ) then
          ∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x (M, I) else 0) =
        ∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0)
          (filProj (L' := L') p S i₀ f x) (M, I) := by
      have hite_sum : (if filDeg p S i₀ M I = f + (p : ℤ) then
            ∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x (M, I) else 0) =
          ∑ k : Fin n, if filDeg p S i₀ M I = f + (p : ℤ) then
            (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x (M, I) else 0 := by
        split_ifs <;> simp
      rw [hite_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≠ i₀
      · rw [ite_eq_left hk]
        change (if filDeg p S i₀ M I = f + (p : ℤ) then
          ExtMod.mulA (SqZeroAlg.linForm (v_out k)) (ExtMod.eps k x) (M, I) else 0) =
          ExtMod.mulA (SqZeroAlg.linForm (v_out k)) (ExtMod.eps k (filProj (L' := L') p S i₀ f x)) (M, I)
        simp only [ExtMod.mulA_apply, ExtMod.eps_apply, filProj_apply]
        have hfil_out : ∀ a : Fin m, a ∉ S → k ∈ I →
            filDeg p S i₀ (M \ {a}) (I.erase k) + (p : ℤ) = filDeg p S i₀ M I := by
          intro a haS hkI
          have hcap : (M \ {a}) ∩ S = M ∩ S := by
            ext b; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hbM, _⟩, hbS⟩; exact ⟨hbM, hbS⟩
            · rintro ⟨hbM, hbS⟩; exact ⟨⟨hbM, fun hba => haS (hba ▸ hbS)⟩, hbS⟩
          have hi0_iff : i₀ ∈ I.erase k ↔ i₀ ∈ I := by
            simp [Finset.mem_erase, hk.symm]
          have herase_comm : (I.erase k).erase i₀ = (I.erase i₀).erase k := Finset.erase_right_comm
          have hk_in : k ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hk, hkI⟩
          have hcard_er : ((I.erase k).erase i₀).card + 1 = (I.erase i₀).card := by
            rw [herase_comm]; exact Finset.card_erase_add_one hk_in
          unfold filDeg
          rw [hcap]
          simp only [hi0_iff]
          have hcard_z : (((I.erase k).erase i₀).card : ℤ) + 1 = ((I.erase i₀).card : ℤ) := by
            exact_mod_cast hcard_er
          rw [← hcard_z]
          split_ifs <;> ring
        by_cases hf : filDeg p S i₀ M I = f + (p : ℤ)
        · rw [ite_eq_left hf]
          refine Finset.sum_congr rfl fun J hJ => ?_
          by_cases hJ1 : J.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
            rw [SqZeroAlg.linForm_coeff_singleton]
            by_cases haS : a ∈ S
            · simp [v_out, haS]
            · split_ifs with hkI hdeg
              · rfl
              · exfalso; apply hdeg; have := hfil_out a haS hkI; omega
              · rfl
          · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hJ1, zero_mul, zero_mul]
        · rw [ite_eq_right hf]
          symm
          refine Finset.sum_eq_zero fun J hJ => ?_
          by_cases hJ1 : J.card = 1
          · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
            rw [SqZeroAlg.linForm_coeff_singleton]
            by_cases haS : a ∈ S
            · simp [v_out, haS]
            · split_ifs with hkI hdeg
              · exfalso; apply hf; have := hfil_out a haS hkI; omega
              · simp
              · simp
          · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hJ1, zero_mul]
      · simp [hk]
    have hite_add : (if filDeg p S i₀ M I = f + (p : ℤ) then
          ExtMod.mulA (SqZeroAlg.linForm Lvec) (ExtMod.eps i₀ x) (M, I) +
          ExtMod.mulA ((SqZeroAlg.linForm Lvec) ^ (p - 1)) (ExtMod.iota i₀ x) (M, I) +
          ∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x (M, I)
        else 0) =
        (if filDeg p S i₀ M I = f + (p : ℤ) then ExtMod.mulA (SqZeroAlg.linForm Lvec) (ExtMod.eps i₀ x) (M, I) else 0) +
        (if filDeg p S i₀ M I = f + (p : ℤ) then ExtMod.mulA ((SqZeroAlg.linForm Lvec) ^ (p - 1)) (ExtMod.iota i₀ x) (M, I) else 0) +
        (if filDeg p S i₀ M I = f + (p : ℤ) then
          ∑ k : Fin n, (if k ≠ i₀ then ExtMod.mulALin (SqZeroAlg.linForm (v_out k)) ∘ₗ ExtMod.eps k else 0) x (M, I) else 0) := by
      split_ifs <;> ring
    rw [hite_add, h1, h2, h3]
  have hDplus_shift : ∀ (f : ℤ) (x : ExtMod L' m n),
      (∀ M I, filDeg p S i₀ M I < f → x (M, I) = 0) →
      (∀ M I, filDeg p S i₀ M I < f + (p : ℤ) + 2 → D_plus x (M, I) = 0) := by
    intro f x hx M I hMI
    dsimp only [D_plus]
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≠ i₀
    · rw [ite_eq_left hk]
      change ExtMod.mulA (SqZeroAlg.linForm (v_in k)) (ExtMod.eps k x) (M, I) = 0
      rw [ExtMod.mulA_apply]
      refine Finset.sum_eq_zero fun J hJ => ?_
      by_cases hJ1 : J.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
        rw [SqZeroAlg.linForm_coeff_singleton]
        by_cases haS : a ∈ S
        · rw [ExtMod.eps_apply]
          split_ifs with hkI
          · have haM : a ∈ M := Finset.mem_powerset.mp hJ (Finset.mem_singleton_self a)
            have hcap : (M \ {a}) ∩ S = (M ∩ S).erase a := by
              ext b; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
            have hi0_iff : i₀ ∈ I.erase k ↔ i₀ ∈ I := by
              simp [Finset.mem_erase, hk.symm]
            have herase_comm : (I.erase k).erase i₀ = (I.erase i₀).erase k := Finset.erase_right_comm
            have hk_in : k ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hk, hkI⟩
            have hcard_er : ((I.erase k).erase i₀).card + 1 = (I.erase i₀).card := by
              rw [herase_comm]; exact Finset.card_erase_add_one hk_in
            have hlt : filDeg p S i₀ (M \ {a}) (I.erase k) < f := by
              unfold filDeg at hMI ⊢
              rw [hcap]
              simp only [hi0_iff]
              have hc1 : (((M ∩ S).erase a).card : ℤ) + 1 = ((M ∩ S).card : ℤ) := by
                have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨haM, haS⟩)
                exact_mod_cast this
              have hc2 : (((I.erase k).erase i₀).card : ℤ) + 1 = ((I.erase i₀).card : ℤ) := by
                exact_mod_cast hcard_er
              rw [← hc1, ← hc2, mul_add, mul_one, mul_add, mul_one] at hMI
              split_ifs at hMI ⊢ <;> linarith
            rw [hx (M \ {a}) (I.erase k) hlt, mul_zero, mul_zero]
          · rw [mul_zero]
        · simp [v_in, haS]
      · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hJ1, zero_mul]
    · simp [hk]
  let Fmax : ℤ := 2 * (m : ℤ) + (p : ℤ) * (n : ℤ) + 1
  have hclimb : ∀ k : ℕ, ∀ x : ExtMod L' m n,
      IsCycle p D_std h x →
      (∀ M I, filDeg p S i₀ M I < Fmax - (k : ℤ) → x (M, I) = 0) →
      IsBoundary p D_std h x := by
    intro k
    induction k with
    | zero =>
        intro x _ hx_low
        refine ⟨0, ExtMod.IsWeight.zero p (h - (p : ℤ)), ?_⟩
        rw [map_zero]
        ext ⟨M, I⟩
        symm
        apply hx_low M I
        have := filDeg_le hp2 S i₀ M I
        dsimp only [Fmax]; omega
    | succ k ih =>
        intro x ⟨hx_wt, hx_cyc⟩ hx_low
        let f : ℤ := Fmax - ((k + 1 : ℕ) : ℤ)
        let xf := filProj (L' := L') p S i₀ f x
        have hxf_wt : ExtMod.IsWeight p h xf := filProj_isWeight S i₀ f h hx_wt
        have hD0_xf : D_0 xf = 0 := by
          rw [← hD0_filProj f x]
          have hD0_eq : D_0 x = -D_plus x := by
            have h1 : D_0 x + D_plus x = 0 := by
              have := congrFun (congrArg DFunLike.coe hD_std_split) x
              rw [LinearMap.add_apply] at this
              rw [← this, hx_cyc]
            exact eq_neg_of_add_eq_zero_left h1
          rw [hD0_eq, map_neg, neg_eq_zero]
          ext ⟨M, I⟩
          rw [filProj_apply]
          split_ifs with hMI
          · exact hDplus_shift f x hx_low M I (by omega)
          · rfl
        obtain ⟨y0, hy0_wt, hy0_eq⟩ := hD0_van xf ⟨hxf_wt, hD0_xf⟩
        let y := filProj (L' := L') p S i₀ (f - (p : ℤ)) y0
        have hy_wt : ExtMod.IsWeight p (h - (p : ℤ)) y :=
          filProj_isWeight S i₀ (f - (p : ℤ)) (h - (p : ℤ)) hy0_wt
        have hD0_y : D_0 y = xf := by
          rw [← hD0_filProj (f - (p : ℤ)) y0, sub_add_cancel, hy0_eq]
          ext ⟨M, I⟩
          simp only [xf, filProj_apply]
          split_ifs <;> rfl
        have hy_low : ∀ M I, filDeg p S i₀ M I < f - (p : ℤ) → y (M, I) = 0 := by
          intro M I hlt
          dsimp only [y]
          rw [filProj_apply, ite_eq_right (by omega)]
        have hDplus_y_low : ∀ M I, filDeg p S i₀ M I < f + 2 → D_plus y (M, I) = 0 := by
          intro M I hlt
          exact hDplus_shift (f - (p : ℤ)) y hy_low M I (by omega)
        let x' := x - D_std y
        have hx'_cyc : IsCycle p D_std h x' := by
          refine ⟨hx_wt.sub ?_, ?_⟩
          · have h1 := hDstd_wt (h - (p : ℤ)) y hy_wt
            rwa [sub_add_cancel] at h1
          · rw [map_sub, hx_cyc, hDstd_sq y, sub_self]
        have hx'_low : ∀ M I, filDeg p S i₀ M I < Fmax - (k : ℤ) → x' (M, I) = 0 := by
          intro M I hlt
          have hstep : x' = (x - xf) - D_plus y := by
            dsimp only [x']
            have h1 : D_std y = xf + D_plus y := by
              rw [hD_std_split, LinearMap.add_apply, hD0_y]
            rw [h1]; abel
          rw [hstep, Pi.sub_apply, Pi.sub_apply]
          have hle_f : filDeg p S i₀ M I ≤ f := by
            dsimp only [f] at hlt ⊢; push_cast; omega
          have hDp0 : D_plus y (M, I) = 0 := hDplus_y_low M I (by omega)
          rw [hDp0, sub_zero]
          by_cases heq : filDeg p S i₀ M I = f
          · simp [xf, filProj_apply, heq]
          · have hlt_f : filDeg p S i₀ M I < f := by omega
            dsimp only [xf]
            rw [hx_low M I hlt_f, filProj_apply, ite_eq_right heq, sub_self]
        obtain ⟨z, hz_wt, hz_eq⟩ := ih x' hx'_cyc hx'_low
        refine ⟨z + y, hz_wt.add hy_wt, ?_⟩
        rw [map_add, hz_eq]
        dsimp only [x']; abel
  intro x hx_cyc
  refine hclimb Fmax.toNat x hx_cyc fun M I hlt => ?_
  exfalso
  have hnn := filDeg_nonneg hp2 S i₀ M I
  have hFnn : 0 ≤ Fmax := by dsimp only [Fmax]; omega
  have htoNat : (Fmax.toNat : ℤ) = Fmax := Int.toNat_of_nonneg hFnn
  omega

/-- **Lemma 6** (A nonzero parameter / fiber bound):
    If the zero-parameter complex `C_0(U')` has no cohomology below weight `b'`,
    then the fiber at `λ_i = β_i^p` (`β ≠ 0`) has no cohomology below weight `|S| + b'`. -/
theorem lemma6_fiber {p m n m' r : ℕ} [CharP L' p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → L')
    (hli : LinearIndependent L' u)
    (β : Fin n → L')
    (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin n, β i * u i a))
    (hr : r = Module.finrank L' (supportedOn (rowSpace (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → L')
    (hu'_li : LinearIndependent L' u')
    (hu'_span : rowSpace (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → L') →ₗ[L'] (Fin m' → L'))
        (rowSpace (Matrix.of u)))
    (b' : ℤ)
    (hC0 : ∀ h < b', CohomVanishes p (ExtMod.koszulDiff p u' (fun _ => (0 : L'))) h) :
    ∀ h < (S.card : ℤ) + b',
      CohomVanishes p (ExtMod.koszulDiff p u (fun i => (β i) ^ p)) h := by
  obtain ⟨hr_pos, hr_le, v, P, Q, hv_0, hv_W, hv_proj, hv_eq_Pu, hu_eq_Qv, hPQ, hQP, hP0_eq_β⟩ :=
    exists_adapted_basis u hli β hβ S hS hr eI u' hu'_li hu'_span
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨Ψ, hΨ_wt, hΨ_inv, hΨ_conj⟩ :=
    conj_to_standard_diff hp hp2 u v β i₀ P Q hv_eq_Pu hu_eq_Qv hPQ hQP hP0_eq_β
  have hS_supp : ∀ a : Fin m, a ∈ S ↔ v i₀ a ≠ 0 := by
    intro a; rw [hS, hv_0]; simp [vecSupp]
  have hD0_van := leading_diff_cohomVanishes hp hp2 hr_pos hr_le S eI v u' hS_supp hv_W hv_proj b' hC0
  have hΨ_conj_symm : ∀ y, Ψ (ExtMod.koszulDiff p u (fun i => (β i) ^ p) (Ψ.symm y)) =
      genDiff (fun k => SqZeroAlg.linForm (v k))
              (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) y := by
    intro y
    rw [hΨ_conj, Ψ.apply_symm_apply]
  have hDstd_sq : ∀ y,
      genDiff (fun k => SqZeroAlg.linForm (v k))
              (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0)
        (genDiff (fun k => SqZeroAlg.linForm (v k))
                 (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) y) = 0 := by
    intro y
    rw [← hΨ_conj_symm y, ← hΨ_conj_symm, Ψ.symm_apply_apply, ExtMod.koszulDiff_sq hp, map_zero]
  have hDstd_wt : ∀ h' y, ExtMod.IsWeight p h' y →
      ExtMod.IsWeight p (h' + (p : ℤ))
        (genDiff (fun k => SqZeroAlg.linForm (v k))
                 (fun k => if k = i₀ then (SqZeroAlg.linForm (v i₀)) ^ (p - 1) else 0) y) := by
    intro h' y hy
    rw [← hΨ_conj_symm y]
    exact hΨ_wt _ _ (ExtMod.koszulDiff_isWeight hp.one_le _ _ (hΨ_inv h' y hy))
  intro h hh
  have hDstd_van := filtration_climbing_vanishes hp2 S i₀ v (hv_W i₀ (by dsimp [i₀]; omega))
    hDstd_sq hDstd_wt (hD0_van h hh)
  exact cohomVanishes_of_conj Ψ hΨ_wt hΨ_inv hΨ_conj hDstd_van

end FiberProof

end AdditiveBases
