/-
  AdditiveBases/Cohomology.lean
  Cohomology tools for the weighted Koszul complex on `ExtMod R m n`:
  1. Basic cycle/boundary lemmas and the cohomology annihilator ideal `cohomAnn`.
  2. Field-extension transfer for `HasNonzeroCohom` and `CohomVanishes`.
  3. Lemma 3: Abstract quotient by a regular element `l` (vanishing, connecting lift,
     connecting injectivity).
  4. Polynomial variable elimination `evalZeroHom` and second grading `j = |I| + 2 * deg_poly`
     (`IsPolyHomog`, `IsJDeg`, `jProj`, graded connecting lift, `d = 0` bound).
  5. Lemma 4: `BoundedFreeComplex`, Schur-complement elimination over local rings
     (`lemma4_local`), prime existence (`exists_prime_of_pow_not_mem`), and the
     prime-localization residue-field fiber theorem (`lemma4_prime_fiber`).
-/
import AdditiveBases.Exterior
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

/-! ### Section 1: Basic cycle/boundary lemmas & annihilator ideal -/

section CycleBoundary

variable {R : Type*} [CommRing R] {m n p : ℕ} {D : ExtMod R m n →ₗ[R] ExtMod R m n} {h : ℤ}

lemma IsCycle.zero : IsCycle p D h (0 : ExtMod R m n) :=
  ⟨ExtMod.IsWeight.zero p h, map_zero D⟩

lemma IsCycle.add {x y : ExtMod R m n} (hx : IsCycle p D h x) (hy : IsCycle p D h y) :
    IsCycle p D h (x + y) :=
  ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩

lemma IsCycle.neg {x : ExtMod R m n} (hx : IsCycle p D h x) :
    IsCycle p D h (-x) :=
  ⟨hx.1.neg, by rw [map_neg, hx.2, neg_zero]⟩

lemma IsCycle.sub {x y : ExtMod R m n} (hx : IsCycle p D h x) (hy : IsCycle p D h y) :
    IsCycle p D h (x - y) :=
  ⟨hx.1.sub hy.1, by rw [map_sub, hx.2, hy.2, sub_zero]⟩

lemma IsCycle.smul (r : R) {x : ExtMod R m n} (hx : IsCycle p D h x) :
    IsCycle p D h (r • x) :=
  ⟨hx.1.smul r, by rw [map_smul, hx.2, smul_zero]⟩

lemma IsCycle.sum {ι : Type*} (s : Finset ι) (f : ι → ExtMod R m n)
    (hf : ∀ i ∈ s, IsCycle p D h (f i)) :
    IsCycle p D h (∑ i ∈ s, f i) :=
  ⟨ExtMod.IsWeight.sum s f (fun i hi => (hf i hi).1),
   by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (hf i hi).2⟩

lemma IsBoundary.zero : IsBoundary p D h (0 : ExtMod R m n) :=
  ⟨0, ExtMod.IsWeight.zero p (h - (p : ℤ)), map_zero D⟩

lemma IsBoundary.add {x y : ExtMod R m n} (hx : IsBoundary p D h x) (hy : IsBoundary p D h y) :
    IsBoundary p D h (x + y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux + uy, hux.add huy, map_add D ux uy⟩

lemma IsBoundary.neg {x : ExtMod R m n} (hx : IsBoundary p D h x) :
    IsBoundary p D h (-x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨-u, hu.neg, map_neg D u⟩

lemma IsBoundary.sub {x y : ExtMod R m n} (hx : IsBoundary p D h x) (hy : IsBoundary p D h y) :
    IsBoundary p D h (x - y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux - uy, hux.sub huy, map_sub D ux uy⟩

lemma IsBoundary.smul (r : R) {x : ExtMod R m n} (hx : IsBoundary p D h x) :
    IsBoundary p D h (r • x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨r • u, hu.smul r, map_smul D r u⟩

lemma IsBoundary.sum {ι : Type*} (s : Finset ι) (f : ι → ExtMod R m n)
    (hf : ∀ i ∈ s, IsBoundary p D h (f i)) :
    IsBoundary p D h (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (IsBoundary.zero (p := p) (D := D) (h := h))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsBoundary.isWeight
    (hD_wt : ∀ h' x, ExtMod.IsWeight p h' x → ExtMod.IsWeight p (h' + (p : ℤ)) (D x))
    {x : ExtMod R m n} (hx : IsBoundary p D h x) :
    ExtMod.IsWeight p h x := by
  rcases hx with ⟨y, hy, rfl⟩
  have h1 := hD_wt (h - (p : ℤ)) y hy
  rwa [sub_add_cancel] at h1

lemma IsBoundary.isCycle
    (hD_wt : ∀ h' x, ExtMod.IsWeight p h' x → ExtMod.IsWeight p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    {x : ExtMod R m n} (hx : IsBoundary p D h x) :
    IsCycle p D h x :=
  ⟨hx.isWeight hD_wt, by rcases hx with ⟨y, _, rfl⟩; exact hD_sq y⟩

/-- The cohomology annihilator ideal `{r : R | IsBoundary p D h (r • z)}`. -/
def cohomAnn (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ) (z : ExtMod R m n) :
    Ideal R where
  carrier := {r : R | IsBoundary p D h (r • z)}
  zero_mem' := by
    show IsBoundary p D h ((0 : R) • z)
    rw [zero_smul]
    exact IsBoundary.zero
  add_mem' {a b} ha hb := by
    show IsBoundary p D h ((a + b) • z)
    rw [add_smul]
    exact ha.add hb
  smul_mem' c {a} ha := by
    show IsBoundary p D h ((c • a) • z)
    rw [smul_eq_mul, mul_smul]
    exact ha.smul c

@[simp] lemma mem_cohomAnn (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ)
    (z : ExtMod R m n) {r : R} :
    r ∈ cohomAnn p D h z ↔ IsBoundary p D h (r • z) := Iff.rfl

end CycleBoundary

/-! ### Section 2: Field-extension cohomology transfer -/

section FieldExt

private def retractExt {K L : Type*} [Field K] [Field L] [Algebra K L] {m n : ℕ}
    (ρ : L →ₗ[K] K) (y : ExtMod L m n) : ExtMod K m n :=
  fun q => ρ (y q)

private lemma retractExt_isWeight {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n p : ℕ} {h : ℤ} (ρ : L →ₗ[K] K) {y : ExtMod L m n} (hy : ExtMod.IsWeight p h y) :
    ExtMod.IsWeight p h (retractExt ρ y) := fun S I hne => by
  simp only [retractExt, hy S I hne, map_zero]

private lemma retractExt_mulA {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (a : SqZeroAlg K m) (y : ExtMod L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractExt ρ (ExtMod.mulA (SqZeroAlg.map φ a) y) = ExtMod.mulA a (retractExt ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [retractExt, ExtMod.mulA_apply, SqZeroAlg.map_coeff, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsmul : φ (a.coeff J) * y (S \ J, I) = (a.coeff J) • y (S \ J, I) := rfl
  rw [hsmul, map_smul, smul_eq_mul]

private lemma retractExt_eps {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (i : Fin n) (y : ExtMod L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractExt ρ (ExtMod.eps i y) = ExtMod.eps i (retractExt ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [retractExt, ExtMod.eps_apply]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hsmul : ((ExtMod.extSign i I : ℤ) : L) * y (S, I.erase i) =
        ((ExtMod.extSign i I : ℤ) : K) • y (S, I.erase i) := by
      show _ = φ ((ExtMod.extSign i I : ℤ) : K) * y (S, I.erase i)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

private lemma retractExt_iota {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n : ℕ} (i : Fin n) (y : ExtMod L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractExt ρ (ExtMod.iota i y) = ExtMod.iota i (retractExt ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [retractExt, ExtMod.iota_apply]
  by_cases hi : i ∉ I
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hsmul : ((ExtMod.extSign i I : ℤ) : L) * y (S, insert i I) =
        ((ExtMod.extSign i I : ℤ) : K) • y (S, insert i I) := by
      show _ = φ ((ExtMod.extSign i I : ℤ) : K) * y (S, insert i I)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

private lemma retractExt_koszulDiff {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} (u : Fin n → Fin m → K) (τ : Fin n → K) (y : ExtMod L m n) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractExt ρ (ExtMod.koszulDiff p (fun i a => φ (u i a)) (fun i => φ (τ i)) y) =
        ExtMod.koszulDiff p u τ (retractExt ρ y) := by
  intro _ ρ
  rw [ExtMod.koszulDiff_apply, ExtMod.koszulDiff_apply]
  ext ⟨S, I⟩
  simp only [retractExt, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ρ (ExtMod.mulA (SqZeroAlg.linForm (fun a => φ (u i a))) (ExtMod.eps i y) (S, I)) =
      ExtMod.mulA (SqZeroAlg.linForm (u i)) (ExtMod.eps i (retractExt ρ y)) (S, I) := by
    rw [← SqZeroAlg.map_linForm φ (u i)]
    have := congrFun (retractExt_mulA φ (SqZeroAlg.linForm (u i)) (ExtMod.eps i y) ρ) (S, I)
    simpa only [retractExt, retractExt_eps φ i y ρ] using this
  have h2 : ρ (φ (τ i) * ExtMod.mulA ((SqZeroAlg.linForm (fun a => φ (u i a))) ^ (p - 1))
        (ExtMod.iota i y) (S, I)) =
      τ i * ExtMod.mulA ((SqZeroAlg.linForm (u i)) ^ (p - 1))
        (ExtMod.iota i (retractExt ρ y)) (S, I) := by
    have hsmul : φ (τ i) * ExtMod.mulA ((SqZeroAlg.linForm (fun a => φ (u i a))) ^ (p - 1))
        (ExtMod.iota i y) (S, I) =
        (τ i) • ExtMod.mulA ((SqZeroAlg.linForm (fun a => φ (u i a))) ^ (p - 1))
        (ExtMod.iota i y) (S, I) := rfl
    rw [hsmul, map_smul, smul_eq_mul, ← SqZeroAlg.map_linForm φ (u i), ← map_pow]
    congr 1
    have := congrFun (retractExt_mulA φ ((SqZeroAlg.linForm (u i)) ^ (p - 1)) (ExtMod.iota i y) ρ)
      (S, I)
    simpa only [retractExt, retractExt_iota φ i y ρ] using this
  rw [h1, h2]

lemma hasNonzeroCohom_field_ext {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} {u : Fin n → Fin m → K} {τ : Fin n → K} {h : ℤ}
    (hz : HasNonzeroCohom p (ExtMod.koszulDiff p u τ) h) :
    HasNonzeroCohom p (ExtMod.koszulDiff p (fun i a => φ (u i a)) (fun i => φ (τ i))) h := by
  let _ : Algebra K L := φ.toAlgebra
  rcases hz with ⟨x, hx_cyc, hx_nbdry⟩
  refine ⟨ExtMod.mapExt φ x, ?_, ?_⟩
  · refine ⟨ExtMod.mapExt_isWeight φ hx_cyc.1, ?_⟩
    rw [← ExtMod.mapExt_koszulDiff φ p u τ x, hx_cyc.2, ExtMod.mapExt_zero]
  · rintro ⟨y, hy_wt, hy_eq⟩
    let b := Module.Basis.ofVectorSpace K L
    have h1ne : b.repr (1 : L) ≠ 0 := by
      intro h0
      have : (1 : L) = 0 := by
        simpa [h0] using (b.repr.symm_apply_apply (1 : L)).symm
      exact one_ne_zero this
    obtain ⟨α, hα⟩ : ∃ α, b.repr (1 : L) α ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h1ne (Finsupp.ext hall)
    let ρ : L →ₗ[K] K := (b.repr (1 : L) α)⁻¹ • b.coord α
    have hρ1 : ρ (1 : L) = 1 := by
      simp only [ρ, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
      exact inv_mul_cancel₀ hα
    have hρ_retract : retractExt ρ (ExtMod.mapExt φ x) = x := by
      ext q
      simp only [retractExt, ExtMod.mapExt_apply]
      have hsmul : φ (x q) = (x q) • (1 : L) := by
        show φ (x q) = φ (x q) * 1
        rw [mul_one]
      rw [hsmul, map_smul, hρ1, smul_eq_mul, mul_one]
    apply hx_nbdry
    refine ⟨retractExt ρ y, retractExt_isWeight ρ hy_wt, ?_⟩
    rw [← retractExt_koszulDiff φ u τ y ρ, hy_eq, hρ_retract]

lemma cohomVanishes_field_ext {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m n p : ℕ} {u : Fin n → Fin m → K} {τ : Fin n → K} {h : ℤ}
    (hv : CohomVanishes p (ExtMod.koszulDiff p u τ) h) :
    CohomVanishes p (ExtMod.koszulDiff p (fun i a => φ (u i a)) (fun i => φ (τ i))) h := by
  let _ : Algebra K L := φ.toAlgebra
  intro x hx
  let b := Module.Basis.ofVectorSpace K L
  let S_supp := Finset.univ.biUnion fun q : Finset (Fin m) × Finset (Fin n) =>
    (b.repr (x q)).support
  have hcyc : ∀ α, IsCycle p (ExtMod.koszulDiff p u τ) h (retractExt (b.coord α) x) := by
    intro α
    refine ⟨retractExt_isWeight (b.coord α) hx.1, ?_⟩
    rw [← retractExt_koszulDiff φ u τ x (b.coord α), hx.2]
    ext q; simp [retractExt]
  have hbdry : ∀ α, IsBoundary p (ExtMod.koszulDiff p u τ) h (retractExt (b.coord α) x) :=
    fun α => hv _ (hcyc α)
  let y_coeff := fun α => Classical.choose (hbdry α)
  have hy_spec : ∀ α, ExtMod.IsWeight p (h - (p : ℤ)) (y_coeff α) ∧
      ExtMod.koszulDiff p u τ (y_coeff α) = retractExt (b.coord α) x :=
    fun α => Classical.choose_spec (hbdry α)
  refine ⟨∑ α ∈ S_supp, (b α) • ExtMod.mapExt φ (y_coeff α), ?_, ?_⟩
  · refine ExtMod.IsWeight.sum S_supp _ fun α _ =>
      (ExtMod.mapExt_isWeight φ (hy_spec α).1).smul (b α)
  · rw [map_sum]
    have hterm : ∀ α ∈ S_supp,
        ExtMod.koszulDiff p (fun i a => φ (u i a)) (fun i => φ (τ i))
          ((b α) • ExtMod.mapExt φ (y_coeff α)) =
          (b α) • ExtMod.mapExt φ (retractExt (b.coord α) x) := by
      intro α _
      rw [map_smul, ← ExtMod.mapExt_koszulDiff φ p u τ (y_coeff α), (hy_spec α).2]
    rw [Finset.sum_congr rfl hterm]
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ExtMod.mapExt_apply, retractExt,
      Module.Basis.coord_apply]
    have hsub : (b.repr (x q)).support ⊆ S_supp :=
      Finset.subset_biUnion_of_mem
        (fun q' : Finset (Fin m) × Finset (Fin n) => (b.repr (x q')).support)
        (Finset.mem_univ q)
    have hsum := b.linearCombination_repr (x q)
    rw [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i)
          (fun i _ => zero_smul K (b i))] at hsum
    trans (∑ α ∈ S_supp, (b.repr (x q) α) • b α)
    · refine Finset.sum_congr rfl fun α _ => ?_
      change b α * φ (b.repr (x q) α) = φ (b.repr (x q) α) * b α
      rw [mul_comm]
    · exact hsum

end FieldExt

/-! ### Section 3: Lemma 3 (Abstract quotient by a regular element `l`) -/

section Lemma3

variable {R R' : Type*} [CommRing R] [CommRing R'] {m n p : ℕ}

private lemma exists_lift_of_surjective (π : R →+* R') (hπ : Function.Surjective π)
    {h : ℤ} {x' : ExtMod R' m n} (hx' : ExtMod.IsWeight p h x') :
    ∃ x : ExtMod R m n, ExtMod.IsWeight p h x ∧ ExtMod.mapExt π x = x' := by
  let x : ExtMod R m n := fun q =>
    if ExtMod.elemWeight p q.1 q.2 = h then Classical.choose (hπ (x' q)) else 0
  refine ⟨x, ?_, ?_⟩
  · intro S I hne
    simp [x, hne]
  · ext ⟨S, I⟩
    simp only [ExtMod.mapExt_apply, x]
    split_ifs with hwt
    · exact Classical.choose_spec (hπ (x' (S, I)))
    · rw [map_zero, hx' S I hwt]

private lemma exists_smul_of_mapExt_eq_zero (π : R →+* R') (l : R)
    (hker : RingHom.ker π = Ideal.span {l})
    {h : ℤ} {x : ExtMod R m n} (hx : ExtMod.IsWeight p h x)
    (h0 : ExtMod.mapExt π x = 0) :
    ∃ y : ExtMod R m n, ExtMod.IsWeight p h y ∧ x = l • y := by
  have hdvd : ∀ q, ∃ r : R, x q = l * r := by
    intro q
    have hq : x q ∈ RingHom.ker π := by
      rw [RingHom.mem_ker]
      exact congrFun h0 q
    rw [hker, Ideal.mem_span_singleton] at hq
    exact hq
  let y : ExtMod R m n := fun q =>
    if ExtMod.elemWeight p q.1 q.2 = h then Classical.choose (hdvd q) else 0
  refine ⟨y, ?_, ?_⟩
  · intro S I hne
    simp [y, hne]
  · ext ⟨S, I⟩
    simp only [Pi.smul_apply, smul_eq_mul, y]
    split_ifs with hwt
    · exact Classical.choose_spec (hdvd (S, I))
    · rw [mul_zero, hx S I hwt]

private lemma smul_cancel_of_regular (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    {x y : ExtMod R m n} (hxy : l • x = l • y) : x = y := by
  ext q
  have h1 : l * (x q - y q) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact congrFun hxy q
  exact sub_eq_zero.mp (hl_reg _ h1)

lemma lemma3_vanishing
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : ExtMod R m n →ₗ[R] ExtMod R m n)
    (D' : ExtMod R' m n →ₗ[R'] ExtMod R' m n)
    (hD_wt : ∀ h' x, ExtMod.IsWeight p h' x → ExtMod.IsWeight p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, ExtMod.mapExt π (D x) = D' (ExtMod.mapExt π x))
    {h : ℤ}
    (hh : CohomVanishes p D h)
    (hhp : CohomVanishes p D (h + (p : ℤ))) :
    CohomVanishes p D' h := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  intro x' hx'
  obtain ⟨x, hx_wt, hx_map⟩ := exists_lift_of_surjective π hπ hx'.1
  have hDx_map : ExtMod.mapExt π (D x) = 0 := by
    rw [hcomm, hx_map, hx'.2]
  obtain ⟨w, hw_wt, hDx_eq⟩ :=
    exists_smul_of_mapExt_eq_zero π l hker (hD_wt h x hx_wt) hDx_map
  have hDw : D w = 0 := by
    apply smul_cancel_of_regular l hl_reg
    rw [smul_zero, ← map_smul, ← hDx_eq, hD_sq]
  have hw_bdry : IsBoundary p D (h + (p : ℤ)) w := hhp w ⟨hw_wt, hDw⟩
  rcases hw_bdry with ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : IsCycle p D h (x - l • u) := by
    refine ⟨hx_wt.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDx_eq, hDu, sub_self]
  rcases hh (x - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  refine ⟨ExtMod.mapExt π y, ExtMod.mapExt_isWeight π hy_wt, ?_⟩
  rw [← hcomm, hDy, ExtMod.mapExt_sub, ExtMod.mapExt_smul, hπl, zero_smul, sub_zero, hx_map]

lemma lemma3_connecting_ann
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : ExtMod R m n →ₗ[R] ExtMod R m n)
    (D' : ExtMod R' m n →ₗ[R'] ExtMod R' m n)
    (hD_wt : ∀ h' x, ExtMod.IsWeight p h' x → ExtMod.IsWeight p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, ExtMod.mapExt π (D x) = D' (ExtMod.mapExt π x))
    {b : ℤ} {w z : ExtMod R m n}
    (hvan : CohomVanishes p D (b - (p : ℤ)))
    (hz_wt : ExtMod.IsWeight p (b - (p : ℤ)) z)
    (hDz : D z = l • w) :
    IsCycle p D' (b - (p : ℤ)) (ExtMod.mapExt π z) ∧
      ∀ r : R, IsBoundary p D' (b - (p : ℤ)) (π r • ExtMod.mapExt π z) ↔
        IsBoundary p D b (r • w) := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  refine ⟨⟨ExtMod.mapExt_isWeight π hz_wt, ?_⟩, ?_⟩
  · rw [← hcomm, hDz, ExtMod.mapExt_smul, hπl, zero_smul]
  · intro r
    constructor
    · rintro ⟨y', hy'_wt, hDy'⟩
      obtain ⟨y, hy_wt, hy_map⟩ := exists_lift_of_surjective π hπ hy'_wt
      have hDy_wt : ExtMod.IsWeight p (b - (p : ℤ)) (D y) := by
        have h1 := hD_wt ((b - (p : ℤ)) - (p : ℤ)) y hy_wt
        rwa [sub_add_cancel] at h1
      have hdiff_wt : ExtMod.IsWeight p (b - (p : ℤ)) (r • z - D y) :=
        (hz_wt.smul r).sub hDy_wt
      have hdiff_map : ExtMod.mapExt π (r • z - D y) = 0 := by
        rw [ExtMod.mapExt_sub, ExtMod.mapExt_smul, hcomm, hy_map, hDy', sub_self]
      obtain ⟨u, hu_wt, hu_eq⟩ := exists_smul_of_mapExt_eq_zero π l hker hdiff_wt hdiff_map
      refine ⟨u, hu_wt, ?_⟩
      apply smul_cancel_of_regular l hl_reg
      rw [← map_smul, ← hu_eq, map_sub, map_smul, hDz, hD_sq, sub_zero, smul_comm]
    · rintro ⟨u, hu_wt, hDu⟩
      have hcyc : IsCycle p D (b - (p : ℤ)) (r • z - l • u) := by
        refine ⟨(hz_wt.smul r).sub (hu_wt.smul l), ?_⟩
        rw [map_sub, map_smul, map_smul, hDz, hDu, smul_comm, sub_self]
      rcases hvan (r • z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
      refine ⟨ExtMod.mapExt π y, ExtMod.mapExt_isWeight π hy_wt, ?_⟩
      rw [← hcomm, hDy, ExtMod.mapExt_sub, ExtMod.mapExt_smul, ExtMod.mapExt_smul,
        hπl, zero_smul, sub_zero]

lemma lemma3_connecting_lift
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l})
    (D : ExtMod R m n →ₗ[R] ExtMod R m n)
    (D' : ExtMod R' m n →ₗ[R'] ExtMod R' m n)
    (hD_wt : ∀ h' x, ExtMod.IsWeight p h' x → ExtMod.IsWeight p (h' + (p : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, ExtMod.mapExt π (D x) = D' (ExtMod.mapExt π x))
    {b : ℤ} {w : ExtMod R m n}
    (hvan : CohomVanishes p D (b - (p : ℤ)))
    (hlw : IsBoundary p D b (l • w)) :
    ∃ z : ExtMod R m n,
      ExtMod.IsWeight p (b - (p : ℤ)) z ∧
      D z = l • w ∧
      IsCycle p D' (b - (p : ℤ)) (ExtMod.mapExt π z) ∧
      ∀ r : R, IsBoundary p D' (b - (p : ℤ)) (π r • ExtMod.mapExt π z) ↔
        IsBoundary p D b (r • w) := by
  rcases hlw with ⟨z, hz_wt, hDz⟩
  have hann := lemma3_connecting_ann π hπ l hl_reg hker D D' hD_wt hD_sq hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hDz, hann.1, hann.2⟩

lemma lemma3_connecting_inj
    (π : R →+* R') (l : R) (hl_ker : π l = 0)
    (D : ExtMod R m n →ₗ[R] ExtMod R m n)
    (D' : ExtMod R' m n →ₗ[R'] ExtMod R' m n)
    (hcomm : ∀ x, ExtMod.mapExt π (D x) = D' (ExtMod.mapExt π x))
    {h : ℤ} {z w : ExtMod R m n}
    (hvan : CohomVanishes p D h)
    (hz : ExtMod.IsWeight p h z)
    (hDz : D z = l • w)
    (hnot : ¬ IsBoundary p D' h (ExtMod.mapExt π z)) :
    ¬ IsBoundary p D (h + (p : ℤ)) w := by
  rintro ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : IsCycle p D h (z - l • u) := by
    refine ⟨hz.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDz, hDu, sub_self]
  rcases hvan (z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  apply hnot
  refine ⟨ExtMod.mapExt π y, ExtMod.mapExt_isWeight π hy_wt, ?_⟩
  rw [← hcomm, hDy, ExtMod.mapExt_sub, ExtMod.mapExt_smul, hl_ker, zero_smul, sub_zero]

end Lemma3

/-! ### Section 4: Polynomial variable elimination `evalZeroHom` & second grading `j = |I| + 2 * deg_poly` -/

section PolyGrading

private lemma poly_coeff_zero {K : Type*} [CommRing K] {σ : Type*} (e : σ →₀ ℕ) :
    (0 : MvPolynomial σ K).coeff e = 0 := by
  rw [AddMonoidAlgebra.coeff_zero]; rfl

private lemma poly_coeff_add {K : Type*} [CommRing K] {σ : Type*}
    (f g : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (f + g).coeff e = f.coeff e + g.coeff e := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

private lemma poly_coeff_neg {K : Type*} [CommRing K] {σ : Type*}
    (f : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (-f).coeff e = -f.coeff e := by
  have h := poly_coeff_add (-f) f e
  rw [neg_add_cancel, poly_coeff_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma poly_coeff_sub {K : Type*} [CommRing K] {σ : Type*}
    (f g : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (f - g).coeff e = f.coeff e - g.coeff e := by
  rw [sub_eq_add_neg, poly_coeff_add, poly_coeff_neg, ← sub_eq_add_neg]

/-- Evaluate variable `0` to `0` and shift variables `1..d` to `0..d-1`. -/
def evalZeroHom (K : Type*) [CommRing K] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) K →+* MvPolynomial (Fin d) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)

@[simp] lemma evalZeroHom_C (K : Type*) [CommRing K] (d : ℕ) (c : K) :
    evalZeroHom K d (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalZeroHom]

@[simp] lemma evalZeroHom_X_zero (K : Type*) [CommRing K] (d : ℕ) :
    evalZeroHom K d (MvPolynomial.X (0 : Fin (d + 1))) = 0 := by
  simp [evalZeroHom]

@[simp] lemma evalZeroHom_X_succ (K : Type*) [CommRing K] (d : ℕ) (i : Fin d) :
    evalZeroHom K d (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [evalZeroHom]

lemma evalZeroHom_rename_succ (K : Type*) [CommRing K] (d : ℕ) (g : MvPolynomial (Fin d) K) :
    evalZeroHom K d (MvPolynomial.rename Fin.succ g) = g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, evalZeroHom_X_succ]

lemma evalZeroHom_surjective (K : Type*) [CommRing K] (d : ℕ) :
    Function.Surjective (evalZeroHom K d) :=
  fun g => ⟨MvPolynomial.rename Fin.succ g, evalZeroHom_rename_succ K d g⟩

private lemma mapDomain_succ_zero {d : ℕ} (e' : Fin d →₀ ℕ) :
    Finsupp.mapDomain Fin.succ e' (0 : Fin (d + 1)) = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i hi

private lemma mapDomain_succ_succ {d : ℕ} (e' : Fin d →₀ ℕ) (i : Fin d) :
    Finsupp.mapDomain Fin.succ e' i.succ = e' i :=
  Finsupp.mapDomain_apply_of_injective (Fin.succ_injective d) e' i

private lemma mapDomain_succ_sum {d : ℕ} (e' : Fin d →₀ ℕ) :
    (Finsupp.mapDomain Fin.succ e').sum (fun _ k => k) = e'.sum (fun _ k => k) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

lemma evalZeroHom_coeff {K : Type*} [CommRing K] {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) K) (e' : Fin d →₀ ℕ) :
    (evalZeroHom K d f).coeff e' = f.coeff (Finsupp.mapDomain Fin.succ e') := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [evalZeroHom, MvPolynomial.eval₂Hom_monomial]
    let gvar : Fin (d + 1) → MvPolynomial (Fin d) K :=
      Fin.cases (motive := fun _ => MvPolynomial (Fin d) K) 0 MvPolynomial.X
    by_cases h0 : e 0 = 0
    · let e₀ : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
      have he : e = Finsupp.mapDomain Fin.succ e₀ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [h0, mapDomain_succ_zero]
        · intro j
          rw [mapDomain_succ_succ]
          exact (Finsupp.comapDomain_apply Fin.succ e _ j).symm
      have hprod : e.prod (fun i k => gvar i ^ k) = MvPolynomial.monomial e₀ (1 : K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        have hsupp : e.support = e₀.support.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
          ext i
          simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hi
            refine Fin.cases (fun h => absurd h0 h) (fun j hj => ⟨j, hj, rfl⟩) i hi
          · rintro ⟨j, hj, rfl⟩
            exact hj
        conv_lhs => rw [hsupp, Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [gvar, e₀, Finsupp.comapDomain_apply]
      change (MvPolynomial.C c * e.prod (fun i k => gvar i ^ k)).coeff e' = _
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : e₀ = e' ↔ e = Finsupp.mapDomain Fin.succ e' := by
        constructor
        · rintro rfl; exact he
        · intro h
          ext j
          rw [Finsupp.comapDomain_apply, h, mapDomain_succ_succ]
      by_cases h1 : e₀ = e'
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
    · have h0mem : (0 : Fin (d + 1)) ∈ e.support := Finsupp.mem_support_iff.mpr h0
      have hprod0 : e.prod (fun i k => gvar i ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero h0mem ?_
        simp [gvar, zero_pow h0]
      change (MvPolynomial.C c * e.prod (fun i k => gvar i ^ k)).coeff e' = _
      rw [hprod0, mul_zero, poly_coeff_zero, MvPolynomial.coeff_monomial]
      have hne : e ≠ Finsupp.mapDomain Fin.succ e' := by
        intro heq
        apply h0
        rw [heq, mapDomain_succ_zero]
      rw [ite_eq_right hne]
  | add p q hp hq =>
    rw [map_add, poly_coeff_add, poly_coeff_add, hp, hq]

lemma evalZeroHom_ker (K : Type*) [CommRing K] (d : ℕ) :
    RingHom.ker (evalZeroHom K d) = Ideal.span {MvPolynomial.X (0 : Fin (d + 1))} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [Ideal.mem_span_singleton]
    have hpos : ∀ e ∈ f.support, 1 ≤ e 0 := by
      intro e he
      by_contra hlt
      have h0 : e 0 = 0 := by omega
      let e' : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
      have hmap : Finsupp.mapDomain Fin.succ e' = e := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [h0, mapDomain_succ_zero]
        · intro j; rw [mapDomain_succ_succ, Finsupp.comapDomain_apply]
      have hcoeff0 : f.coeff e = 0 := by
        rw [← hmap, ← evalZeroHom_coeff, hf, poly_coeff_zero]
      exact (Finsupp.mem_support_iff.mp he) hcoeff0
    let g : MvPolynomial (Fin (d + 1)) K :=
      ∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (f.coeff e)
    refine ⟨g, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have heq : Finsupp.single (0 : Fin (d + 1)) 1 + (e - Finsupp.single 0 1) = e := by
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hi : (0 : Fin (d + 1)) = i
      · subst hi
        have h1 := hpos e he
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hi]
        omega
    rw [heq]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact evalZeroHom_X_zero K d

lemma mvPoly_X_regular {K : Type*} [CommRing K] {σ : Type*} (i : σ)
    (f : MvPolynomial σ K) (h : MvPolynomial.X i * f = 0) : f = 0 := by
  ext e
  rw [poly_coeff_zero]
  have h1 : (MvPolynomial.X i * f).coeff (Finsupp.single i 1 + e) = f.coeff e := by
    rw [MvPolynomial.X, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single i 1, e)]
    · simp [MvPolynomial.coeff_monomial]
    · rintro ⟨a, b⟩ hab hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with ha
      · exfalso
        apply hne
        rw [Finset.mem_antidiagonal] at hab
        subst ha
        have hb : b = e := add_left_cancel hab
        subst hb
        rfl
      · simp
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)
  rw [← h1, h, poly_coeff_zero]

lemma mvPoly_charP {K : Type*} [CommRing K] {σ : Type*} {p : ℕ} [CharP K p] :
    CharP (MvPolynomial σ K) p :=
  ⟨fun n => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := K)), MvPolynomial.C_eq_zero,
      CharP.cast_eq_zero_iff K p n]⟩

/-- Polynomial homogeneity of degree `b`. -/
def IsPolyHomog {K : Type*} [CommRing K] {σ : Type*} (b : ℕ) (f : MvPolynomial σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.sum (fun _ k => k) ≠ b → f.coeff e = 0

lemma IsPolyHomog.zero {K : Type*} [CommRing K] {σ : Type*} (b : ℕ) :
    IsPolyHomog b (0 : MvPolynomial σ K) := fun e _ => poly_coeff_zero e

lemma IsPolyHomog.C {K : Type*} [CommRing K] {σ : Type*} (c : K) :
    IsPolyHomog 0 (MvPolynomial.C c : MvPolynomial σ K) := by
  intro e he
  rw [MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0; simp at he
  · rfl

lemma IsPolyHomog.X {K : Type*} [CommRing K] {σ : Type*} (i : σ) :
    IsPolyHomog 1 (MvPolynomial.X i : MvPolynomial σ K) := by
  intro e he
  rw [MvPolynomial.coeff_X]
  split_ifs with h1
  · subst h1; simp at he
  · rfl

lemma IsPolyHomog.add {K : Type*} [CommRing K] {σ : Type*} {b : ℕ}
    {f g : MvPolynomial σ K} (hf : IsPolyHomog b f) (hg : IsPolyHomog b g) :
    IsPolyHomog b (f + g) := fun e he => by
  rw [poly_coeff_add, hf e he, hg e he, add_zero]

lemma IsPolyHomog.smul {K : Type*} [CommRing K] {σ : Type*} {b : ℕ}
    (c : K) {f : MvPolynomial σ K} (hf : IsPolyHomog b f) :
    IsPolyHomog b (c • f) := fun e he => by
  rw [MvPolynomial.coeff_smul, hf e he, smul_zero]

lemma IsPolyHomog.mul {K : Type*} [CommRing K] {σ : Type*} {a b : ℕ}
    {f g : MvPolynomial σ K} (hf : IsPolyHomog a f) (hg : IsPolyHomog b g) :
    IsPolyHomog (a + b) (f * g) := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
    rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  by_cases ha : p.1.sum (fun _ k => k) = a
  · have hb : p.2.sum (fun _ k => k) ≠ b := by omega
    rw [hg p.2 hb, mul_zero]
  · rw [hf p.1 ha, zero_mul]

lemma evalZeroHom_isPolyHomog {K : Type*} [CommRing K] {d b : ℕ}
    {f : MvPolynomial (Fin (d + 1)) K} (hf : IsPolyHomog b f) :
    IsPolyHomog b (evalZeroHom K d f) := by
  intro e' he'
  rw [evalZeroHom_coeff]
  apply hf
  rwa [mapDomain_succ_sum]

/-- Second grading `j = |I| + 2 * deg_poly` on `ExtMod (MvPolynomial (Fin d) K) m n`. -/
def IsJDeg {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) : Prop :=
  ∀ S I e, (x (S, I)).coeff e ≠ 0 → I.card + 2 * (e.sum fun _ k => k) = j

/-- Projection onto the `j`-homogeneous component for the second grading `j = |I| + 2 * deg_poly`. -/
def jProj {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) : ExtMod (MvPolynomial (Fin d) K) m n :=
  fun q =>
    ∑ e ∈ (x q).support.filter (fun e => q.2.card + 2 * (e.sum fun _ k => k) = j),
      MvPolynomial.monomial e ((x q).coeff e)

@[simp] lemma jProj_coeff {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) (S : Finset (Fin m)) (I : Finset (Fin n))
    (e : Fin d →₀ ℕ) :
    (jProj j x (S, I)).coeff e =
      if I.card + 2 * (e.sum fun _ k => k) = j then (x (S, I)).coeff e else 0 := by
  simp only [jProj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hj : I.card + 2 * (e.sum fun _ k => k) = j
  · rw [ite_eq_left hj]
    by_cases hmem : e ∈ (x (S, I)).support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hj⟩) hnot
    · have h0 : (x (S, I)).coeff e = 0 := by
        simpa [Finsupp.mem_support_iff] using hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun hbe => hmem (hbe ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ e := fun hbe => hj (hbe ▸ (Finset.mem_filter.mp hb).2)
    simp [hne]

lemma jProj_isJDeg {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    IsJDeg j (jProj j x) := by
  intro S I e hne
  rw [jProj_coeff] at hne
  by_contra h
  exact hne (ite_eq_right h)

lemma IsJDeg.jProj_eq {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ}
    {x : ExtMod (MvPolynomial (Fin d) K) m n} (hx : IsJDeg j x) :
    jProj j x = x := by
  ext ⟨S, I⟩ e
  rw [jProj_coeff]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (hx S I e hne)

lemma jProj_isWeight {K : Type*} [CommRing K] {d m n p : ℕ} {h : ℤ} (j : ℕ)
    {x : ExtMod (MvPolynomial (Fin d) K) m n} (hx : ExtMod.IsWeight p h x) :
    ExtMod.IsWeight p h (jProj j x) := by
  intro S I hne
  ext e
  rw [jProj_coeff, hx S I hne, poly_coeff_zero, ite_self]

lemma jProj_zero {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) :
    jProj j (0 : ExtMod (MvPolynomial (Fin d) K) m n) = 0 := by
  ext ⟨S, I⟩ e
  simp

lemma jProj_add {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x y : ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj j (x + y) = jProj j x + jProj j y := by
  ext ⟨S, I⟩ e
  simp only [Pi.add_apply, poly_coeff_add, jProj_coeff]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]

lemma jProj_neg {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj j (-x) = -jProj j x := by
  ext ⟨S, I⟩ e
  simp only [Pi.neg_apply, poly_coeff_neg, jProj_coeff]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]

lemma jProj_sub {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (x y : ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj j (x - y) = jProj j x - jProj j y := by
  ext ⟨S, I⟩ e
  simp only [Pi.sub_apply, poly_coeff_sub, jProj_coeff]
  by_cases h : I.card + 2 * (e.sum fun _ k => k) = j
  · simp [h]
  · simp [h]

lemma jProj_sum {K : Type*} [CommRing K] {d m n : ℕ} {ι : Type*} (j : ℕ)
    (s : Finset ι) (f : ι → ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj j (∑ i ∈ s, f i) = ∑ i ∈ s, jProj j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [jProj_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, jProj_add, ih]

lemma exists_sum_jProj {K : Type*} [CommRing K] {d m n : ℕ}
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    ∃ J : ℕ, x = ∑ j ∈ Finset.range J, jProj j x := by
  let M : ℕ := Finset.univ.sup fun q : Finset (Fin m) × Finset (Fin n) =>
    (x q).support.sup fun e => q.2.card + 2 * (e.sum fun _ k => k)
  refine ⟨M + 1, ?_⟩
  ext ⟨S, I⟩ e
  rw [Finset.sum_apply, MvPolynomial.coeff_sum]
  simp only [jProj_coeff]
  by_cases h0 : (x (S, I)).coeff e = 0
  · rw [h0]
    symm
    refine Finset.sum_eq_zero fun j _ => by simp
  · have hmem_supp : e ∈ (x (S, I)).support := Finsupp.mem_support_iff.mpr h0
    have hle1 : I.card + 2 * (e.sum fun _ k => k) ≤
        (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ k => k)) :=
      Finset.le_sup (f := fun e' => I.card + 2 * (e'.sum fun _ k => k)) hmem_supp
    have hle2 : (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ k => k)) ≤ M :=
      Finset.le_sup (f := fun q : Finset (Fin m) × Finset (Fin n) =>
        (x q).support.sup fun e' => q.2.card + 2 * (e'.sum fun _ k => k))
        (Finset.mem_univ (S, I))
    have hlt : I.card + 2 * (e.sum fun _ k => k) < M + 1 := Nat.lt_succ_of_le (le_trans hle1 hle2)
    rw [Finset.sum_eq_single (I.card + 2 * (e.sum fun _ k => k))]
    · simp
    · intro b _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot

private lemma jProj_mulA_C {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    (a : SqZeroAlg K m) (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    ExtMod.mulA (SqZeroAlg.map MvPolynomial.C a) (jProj j x) =
      jProj j (ExtMod.mulA (SqZeroAlg.map MvPolynomial.C a) x) := by
  ext ⟨S, I⟩ e
  simp only [ExtMod.mulA_apply, SqZeroAlg.map_coeff, jProj_coeff, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul]
  split_ifs with hj
  · rfl
  · simp

private lemma jProj_eps {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) (i : Fin n)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    ExtMod.eps i (jProj j x) = jProj (j + 1) (ExtMod.eps i x) := by
  ext ⟨S, I⟩ e
  simp only [ExtMod.eps_apply, jProj_coeff]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hsign : ((ExtMod.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((ExtMod.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, jProj_coeff]
    have hcard : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
    have hiff : (I.erase i).card + 2 * (e.sum fun _ k => k) = j ↔
        I.card + 2 * (e.sum fun _ k => k) = j + 1 := by omega
    by_cases h1 : (I.erase i).card + 2 * (e.sum fun _ k => k) = j
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), mul_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, poly_coeff_zero, ite_self]

private lemma jProj_zero_eps {K : Type*} [CommRing K] {d m n : ℕ} (i : Fin n)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj 0 (ExtMod.eps i x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [jProj_coeff, ExtMod.eps_apply, Pi.zero_apply, poly_coeff_zero]
  by_cases hi : i ∈ I
  · have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hne : I.card + 2 * (e.sum fun _ k => k) ≠ 0 := by omega
    rw [ite_eq_right hne]
  · rw [ite_eq_right hi, poly_coeff_zero, ite_self]

private lemma jProj_iota_succ {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ) (i : Fin n)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    ExtMod.iota i (jProj (j + 1) x) = jProj j (ExtMod.iota i x) := by
  ext ⟨S, I⟩ e
  simp only [ExtMod.iota_apply, jProj_coeff]
  by_cases hi : i ∉ I
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hsign : ((ExtMod.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((ExtMod.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, jProj_coeff]
    have hcard : (insert i I).card = I.card + 1 := Finset.card_insert_of_notMem hi
    have hiff : (insert i I).card + 2 * (e.sum fun _ k => k) = j + 1 ↔
        I.card + 2 * (e.sum fun _ k => k) = j := by omega
    by_cases h1 : (insert i I).card + 2 * (e.sum fun _ k => k) = j + 1
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), mul_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, poly_coeff_zero, ite_self]

private lemma iota_jProj_zero {K : Type*} [CommRing K] {d m n : ℕ} (i : Fin n)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    ExtMod.iota i (jProj 0 x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [ExtMod.iota_apply, Pi.zero_apply, poly_coeff_zero]
  by_cases hi : i ∉ I
  · rw [ite_eq_left hi]
    have hsign : ((ExtMod.extSign i I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((ExtMod.extSign i I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, jProj_coeff]
    have hpos : 0 < (insert i I).card := Finset.card_pos.mpr ⟨i, Finset.mem_insert_self i I⟩
    have hne : (insert i I).card + 2 * (e.sum fun _ k => k) ≠ 0 := by omega
    rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right hi, poly_coeff_zero]

lemma jProj_smul_homog1 {K : Type*} [CommRing K] {d m n : ℕ} (j : ℕ)
    {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    l • jProj j x = jProj (j + 2) (l • x) := by
  ext ⟨S, I⟩ e
  simp only [Pi.smul_apply, smul_eq_mul, jProj_coeff, MvPolynomial.coeff_mul]
  by_cases hj : I.card + 2 * (e.sum fun _ k => k) = j + 2
  · rw [ite_eq_left hj]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ k => k) = 1
    · have hj2 : I.card + 2 * (p.2.sum fun _ k => k) = j := by omega
      rw [ite_eq_left hj2]
    · rw [hl p.1 h1, zero_mul, zero_mul]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ k => k) = 1
    · have hj2 : I.card + 2 * (p.2.sum fun _ k => k) ≠ j := by omega
      rw [ite_eq_right hj2, mul_zero]
    · rw [hl p.1 h1, zero_mul]

lemma jProj_lt_two_smul_homog1 {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ} (hj : j < 2)
    {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj j (l • x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [jProj_coeff, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, poly_coeff_zero]
  split_ifs with he
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ k => k) = p.1.sum (fun _ k => k) + p.2.sum (fun _ k => k) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have hne1 : p.1.sum (fun _ k => k) ≠ 1 := by omega
    rw [hl p.1 hne1, zero_mul]
  · rfl

lemma IsJDeg.smul_homog1 {K : Type*} [CommRing K] {d m n : ℕ} {j : ℕ}
    {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    {x : ExtMod (MvPolynomial (Fin d) K) m n} (hx : IsJDeg j x) :
    IsJDeg (j + 2) (l • x) := by
  rw [← hx.jProj_eq, jProj_smul_homog1 j hl x]
  exact jProj_isJDeg (j + 2) (l • x)

lemma jProj_koszulDiff {K : Type*} [CommRing K] {d m n p : ℕ} (j : ℕ)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ (jProj j x) =
      jProj (j + 1) (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [ExtMod.koszulDiff_apply, ExtMod.koszulDiff_apply, jProj_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jProj_add]
  have h1 : ExtMod.mulA (SqZeroAlg.linForm (fun a => MvPolynomial.C (u i a)))
      (ExtMod.eps i (jProj j x)) =
      jProj (j + 1) (ExtMod.mulA (SqZeroAlg.linForm (fun a => MvPolynomial.C (u i a)))
        (ExtMod.eps i x)) := by
    rw [← SqZeroAlg.map_linForm MvPolynomial.C (u i), jProj_eps, jProj_mulA_C]
  have h2 : τ i • ExtMod.mulA ((SqZeroAlg.linForm (fun a => MvPolynomial.C (u i a))) ^ (p - 1))
      (ExtMod.iota i (jProj j x)) =
      jProj (j + 1) (τ i • ExtMod.mulA ((SqZeroAlg.linForm (fun a => MvPolynomial.C (u i a))) ^ (p - 1))
        (ExtMod.iota i x)) := by
    cases j with
    | zero =>
      rw [iota_jProj_zero, ExtMod.mulA_zero_right, smul_zero,
        jProj_lt_two_smul_homog1 (by omega : 0 + 1 < 2) (hτ i)]
    | succ k =>
      rw [← SqZeroAlg.map_linForm MvPolynomial.C (u i), ← map_pow,
        jProj_iota_succ, jProj_mulA_C, jProj_smul_homog1 k (hτ i)]
  rw [h1, h2]

lemma jProj_zero_koszulDiff {K : Type*} [CommRing K] {d m n p : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    (x : ExtMod (MvPolynomial (Fin d) K) m n) :
    jProj 0 (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ x) = 0 := by
  rw [ExtMod.koszulDiff_apply, jProj_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [jProj_add, ← SqZeroAlg.map_linForm MvPolynomial.C (u i), ← jProj_mulA_C,
    jProj_zero_eps, ExtMod.mulA_zero_right, zero_add,
    jProj_lt_two_smul_homog1 (by omega : 0 < 2) (hτ i)]

lemma IsJDeg.koszulDiff {K : Type*} [CommRing K] {d m n p j : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {x : ExtMod (MvPolynomial (Fin d) K) m n} (hx : IsJDeg j x) :
    IsJDeg (j + 1) (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [← hx.jProj_eq, jProj_koszulDiff j u τ hτ x]
  exact jProj_isJDeg (j + 1) _

lemma evalZeroHom_isJDeg {K : Type*} [CommRing K] {d m n j : ℕ}
    {x : ExtMod (MvPolynomial (Fin (d + 1)) K) m n} (hx : IsJDeg j x) :
    IsJDeg j (ExtMod.mapExt (evalZeroHom K d) x) := by
  intro S I e' hne
  simp only [ExtMod.mapExt_apply, evalZeroHom_coeff] at hne
  have h1 := hx S I (Finsupp.mapDomain Fin.succ e') hne
  rwa [mapDomain_succ_sum] at h1

lemma jProj_isBoundary {K : Type*} [CommRing K] {d m n p : ℕ} (j : ℕ)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {h : ℤ} {x : ExtMod (MvPolynomial (Fin d) K) m n}
    (hx : IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h x) :
    IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h (jProj j x) := by
  rcases hx with ⟨y, hy_wt, rfl⟩
  cases j with
  | zero =>
    rw [jProj_zero_koszulDiff u τ hτ y]
    exact IsBoundary.zero
  | succ k =>
    exact ⟨jProj k y, jProj_isWeight k hy_wt, jProj_koszulDiff k u τ hτ y⟩

lemma exists_jDeg_cycle_of_not_boundary {K : Type*} [CommRing K] {d m n p : ℕ}
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {h : ℤ} {z : ExtMod (MvPolynomial (Fin d) K) m n}
    (hz : IsCycle p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h z)
    (hnb : ¬ IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h z) :
    ∃ j : ℕ,
      let D := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ
      let z' := jProj j z
      IsCycle p D h z' ∧
      IsJDeg j z' ∧
      ¬ IsBoundary p D h z' ∧
      ∀ l : MvPolynomial (Fin d) K, IsPolyHomog 1 l →
        IsBoundary p D h (l • z) → IsBoundary p D h (l • z') := by
  let D := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ
  obtain ⟨J, hsum⟩ := exists_sum_jProj z
  have hex : ∃ j ∈ Finset.range J, ¬ IsBoundary p D h (jProj j z) := by
    by_contra hall
    push Not at hall
    apply hnb
    rw [hsum]
    exact IsBoundary.sum (Finset.range J) (fun j => jProj j z) hall
  rcases hex with ⟨j, _, hj_nb⟩
  refine ⟨j, ?_, jProj_isJDeg j z, hj_nb, ?_⟩
  · refine ⟨jProj_isWeight j hz.1, ?_⟩
    show D (jProj j z) = 0
    rw [jProj_koszulDiff j u τ hτ z, hz.2, jProj_zero]
  · intro l hl hlb
    show IsBoundary p D h (l • jProj j z)
    rw [jProj_smul_homog1 j hl z]
    exact jProj_isBoundary (j + 2) u τ hτ hlb

lemma lemma3_connecting_lift_jDeg {K : Type*} [CommRing K] {d m n p jw : ℕ}
    [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (τ : Fin n → MvPolynomial (Fin (d + 1)) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {b : ℤ} {w : ExtMod (MvPolynomial (Fin (d + 1)) K) m n}
    (hjw : IsJDeg jw w)
    (hvan : CohomVanishes p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) (b - (p : ℤ)))
    (hlw : IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b
      ((MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w)) :
    let D := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ
    let D' := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) (fun i => evalZeroHom K d (τ i))
    ∃ z : ExtMod (MvPolynomial (Fin (d + 1)) K) m n,
      ExtMod.IsWeight p (b - (p : ℤ)) z ∧
      IsJDeg (jw + 1) z ∧
      D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w ∧
      IsCycle p D' (b - (p : ℤ)) (ExtMod.mapExt (evalZeroHom K d) z) ∧
      IsJDeg (jw + 1) (ExtMod.mapExt (evalZeroHom K d) z) ∧
      ∀ r : MvPolynomial (Fin (d + 1)) K,
        IsBoundary p D' (b - (p : ℤ)) (evalZeroHom K d r • ExtMod.mapExt (evalZeroHom K d) z) ↔
          IsBoundary p D b (r • w) := by
  let _ : CharP (MvPolynomial (Fin (d + 1)) K) p := mvPoly_charP
  let D := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ
  let D' := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) (fun i => evalZeroHom K d (τ i))
  rcases hlw with ⟨z₀, hz₀_wt, hDz₀⟩
  let z := jProj (jw + 1) z₀
  have hz_wt : ExtMod.IsWeight p (b - (p : ℤ)) z := jProj_isWeight (jw + 1) hz₀_wt
  have hz_j : IsJDeg (jw + 1) z := jProj_isJDeg (jw + 1) z₀
  have hDz : D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w := by
    show D (jProj (jw + 1) z₀) = _
    rw [jProj_koszulDiff (jw + 1) u τ hτ z₀, hDz₀]
    exact (hjw.smul_homog1 (IsPolyHomog.X (0 : Fin (d + 1)))).jProj_eq
  have hcomm : ∀ x, ExtMod.mapExt (evalZeroHom K d) (D x) = D' (ExtMod.mapExt (evalZeroHom K d) x) := by
    intro x
    have h1 := ExtMod.mapExt_koszulDiff (evalZeroHom K d) p
      (fun i a => MvPolynomial.C (u i a)) τ x
    simpa only [evalZeroHom_C] using h1
  have hann := lemma3_connecting_ann
    (evalZeroHom K d) (evalZeroHom_surjective K d)
    (MvPolynomial.X (0 : Fin (d + 1))) (mvPoly_X_regular (0 : Fin (d + 1)))
    (evalZeroHom_ker K d)
    D D'
    (fun h' x hx => ExtMod.koszulDiff_isWeight hp.one_le _ _ hx)
    (fun x => ExtMod.koszulDiff_sq hp _ _ x)
    hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hz_j, hDz, hann.1, evalZeroHom_isJDeg hz_j, hann.2⟩

lemma fin0_isJDeg_bound {K : Type*} [CommRing K] {m n j : ℕ}
    {x : ExtMod (MvPolynomial (Fin 0) K) m n} (hj : IsJDeg j x) (hx : x ≠ 0) :
    j ≤ n ∧ ∀ S I, x (S, I) ≠ 0 → I.card = j := by
  have hcard : ∀ S I, x (S, I) ≠ 0 → I.card = j := by
    intro S I hSI
    have hex : ∃ e : Fin 0 →₀ ℕ, (x (S, I)).coeff e ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hSI
      ext e
      rw [hall e, poly_coeff_zero]
    rcases hex with ⟨e, he⟩
    have he0 : e = 0 := Finsupp.ext fun i => i.elim0
    have h1 := hj S I e he
    rw [he0, Finsupp.sum_zero_index, mul_zero, add_zero] at h1
    exact h1
  refine ⟨?_, hcard⟩
  have hex : ∃ q : Finset (Fin m) × Finset (Fin n), x q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex with ⟨⟨S, I⟩, hSI⟩
  rw [← hcard S I hSI]
  exact Finset.card_le_univ I |>.trans (by simp)

lemma fin0_isJDeg_weight_ge {K : Type*} [CommRing K] {m n p : ℕ} {h : ℤ}
    {x : ExtMod (MvPolynomial (Fin 0) K) m n}
    (hj : IsJDeg n x) (hw : ExtMod.IsWeight p h x) (hx : x ≠ 0) :
    ((p : ℤ) - 2) * (n : ℤ) ≤ h := by
  have hex : ∃ q : Finset (Fin m) × Finset (Fin n), x q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex with ⟨⟨S, I⟩, hSI⟩
  have hI : I.card = n := (fin0_isJDeg_bound hj hx).2 S I hSI
  have hwt : ExtMod.elemWeight p S I = h := by
    by_contra hne
    exact hSI (hw S I hne)
  rw [← hwt, ExtMod.elemWeight, hI]
  linarith [Nat.cast_nonneg (α := ℤ) S.card]

end PolyGrading

/-! ### Section 5: Lemma 4 (`BoundedFreeComplex` Schur complement + prime-localization fiber) -/

section Lemma4

/-- A bounded cochain complex of finite free `R`-modules with explicit finite bases `idx i`. -/
structure BoundedFreeComplex (R : Type*) [CommRing R] where
  bound : ℕ
  idx : ℕ → Type
  [fin : ∀ i, Fintype (idx i)]
  [dec : ∀ i, DecidableEq (idx i)]
  idx_empty : ∀ i > bound, IsEmpty (idx i)
  d : ∀ i, Matrix (idx (i + 1)) (idx i) R
  d_sq : ∀ i, d (i + 1) * d i = 0

attribute [instance] BoundedFreeComplex.fin BoundedFreeComplex.dec

namespace BoundedFreeComplex

section BasicComplex

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma matrix_map_mul {α β γ : Type*} [Fintype β]
    (φ : R →+* S) (A : Matrix α β R) (B : Matrix β γ R) :
    A.map φ * B.map φ = (A * B).map φ := by
  ext r c
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_mulVec {α β : Type*} [Fintype β]
    (φ : R →+* S) (A : Matrix α β R) (v : β → R) :
    A.map φ *ᵥ (fun b => φ (v b)) = fun a => φ ((A *ᵥ v) a) := by
  ext a
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Base change of a `BoundedFreeComplex R` along `φ : R →+* S`. -/
def map (φ : R →+* S) (C : BoundedFreeComplex R) : BoundedFreeComplex S where
  bound := C.bound
  idx := C.idx
  fin := C.fin
  dec := C.dec
  idx_empty := C.idx_empty
  d i := (C.d i).map φ
  d_sq i := by
    rw [matrix_map_mul, C.d_sq i]
    ext r c; simp

/-- Boundary predicate at degree `k` in `C`. -/
def IsBdry (C : BoundedFreeComplex R) : (k : ℕ) → (C.idx k → R) → Prop
  | 0, x => x = 0
  | k + 1, x => ∃ y : C.idx k → R, C.d k *ᵥ y = x

/-- Nonzero cohomology in degree `k` of `C`. -/
def HasNonzeroH (C : BoundedFreeComplex R) (k : ℕ) : Prop :=
  ∃ x : C.idx k → R, C.d k *ᵥ x = 0 ∧ ¬ C.IsBdry k x

lemma isBdry_zero (C : BoundedFreeComplex R) (k : ℕ) : C.IsBdry k 0 := by
  cases k with
  | zero => rfl
  | succ k => exact ⟨0, Matrix.mulVec_zero _⟩

lemma isBdry_add (C : BoundedFreeComplex R) {k : ℕ} {x y : C.idx k → R}
    (hx : C.IsBdry k x) (hy : C.IsBdry k y) : C.IsBdry k (x + y) := by
  cases k with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    simp [IsBdry, hx, hy]
  | succ k =>
    rcases hx with ⟨ux, rfl⟩
    rcases hy with ⟨uy, rfl⟩
    exact ⟨ux + uy, Matrix.mulVec_add _ ux uy⟩

/-- Total rank `∑_{i=0}^{bound} |idx i|` used as induction measure for Schur elimination. -/
def totalRank (C : BoundedFreeComplex R) : ℕ :=
  ∑ i ∈ Finset.range (C.bound + 1), Fintype.card (C.idx i)

lemma hasNonzeroH_of_eq_d {C₁ C₂ : BoundedFreeComplex R}
    (hidx : C₁.idx = C₂.idx)
    (hd : ∀ i r c, C₁.d i (hidx ▸ r) (hidx ▸ c) = C₂.d i r c)
    {k : ℕ} :
    C₁.HasNonzeroH k ↔ C₂.HasNonzeroH k := by
  cases C₁ with
  | @mk b1 idx1 fin1 dec1 e1 d1 sq1 =>
  cases C₂ with
  | @mk b2 idx2 fin2 dec2 e2 d2 sq2 =>
  dsimp only at hidx hd
  subst hidx
  have hfin : fin1 = fin2 := funext fun i => Subsingleton.elim _ _
  subst hfin
  have hdec : dec1 = dec2 := funext fun i => Subsingleton.elim _ _
  subst hdec
  have hd' : ∀ i, d1 i = d2 i := fun i => by ext r c; exact hd i r c
  have hmul : ∀ i (v : idx1 i → R), d1 i *ᵥ v = d2 i *ᵥ v := fun i v => by rw [hd' i]
  have hbdry : ∀ (k : ℕ) (x : idx1 k → R),
      IsBdry ⟨b1, idx1, e1, d1, sq1⟩ k x ↔ IsBdry ⟨b2, idx1, e2, d2, sq2⟩ k x := by
    intro k x
    cases k with
    | zero => rfl
    | succ k => simp only [IsBdry, hmul]
  simp only [HasNonzeroH, hmul, hbdry]

end BasicComplex

/-! #### Schur-complement elimination of a unit entry -/

section SchurElim

variable {R : Type*} [CommRing R]

/-- Predicate of basis indices kept after eliminating `(a₀ : idx (i₀ + 1), b₀ : idx i₀)`. -/
def elimKeep (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    (i : ℕ) (x : idx i) : Prop :=
  (∀ h : i = i₀, h ▸ x ≠ b₀) ∧ (∀ h : i = i₀ + 1, h ▸ x ≠ a₀)

/-- Basis index subtype kept after elimination. -/
abbrev elimIdx (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (i : ℕ) : Type :=
  { x : C.idx i // elimKeep C.idx i₀ a₀ b₀ i x }

lemma elimKeep_i0 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀) (x : idx i₀) :
    elimKeep idx i₀ a₀ b₀ i₀ x ↔ x ≠ b₀ := by
  constructor
  · intro h; exact h.1 rfl
  · intro hx
    refine ⟨fun h => ?_, fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_self i₀))⟩
    cases h; exact hx

lemma elimKeep_i0_succ (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    (x : idx (i₀ + 1)) :
    elimKeep idx i₀ a₀ b₀ (i₀ + 1) x ↔ x ≠ a₀ := by
  constructor
  · intro h; exact h.2 rfl
  · intro hx
    refine ⟨fun h => absurd h (Nat.succ_ne_self i₀), fun h => ?_⟩
    cases h; exact hx

lemma elimKeep_other (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    {i : ℕ} (h1 : i ≠ i₀) (h2 : i ≠ i₀ + 1) (x : idx i) :
    elimKeep idx i₀ a₀ b₀ i x :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩

private lemma sum_split_elimKeep_i0 (C : BoundedFreeComplex R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (f : C.idx i₀ → R) :
    ∑ x : C.idx i₀, f x = f b₀ + ∑ x : elimIdx C i₀ a₀ b₀ i₀, f x.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b₀)]
  congr 1
  refine Finset.sum_bij
    (fun x hx => ⟨x, (elimKeep_i0 C.idx i₀ a₀ b₀ x).mpr (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨(elimKeep_i0 C.idx i₀ a₀ b₀ x.1).mp x.2,
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma sum_split_elimKeep_i0_succ (C : BoundedFreeComplex R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (f : C.idx (i₀ + 1) → R) :
    ∑ x : C.idx (i₀ + 1), f x = f a₀ + ∑ x : elimIdx C i₀ a₀ b₀ (i₀ + 1), f x.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  congr 1
  refine Finset.sum_bij
    (fun x hx => ⟨x, (elimKeep_i0_succ C.idx i₀ a₀ b₀ x).mpr (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨(elimKeep_i0_succ C.idx i₀ a₀ b₀ x.1).mp x.2,
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma sum_elimKeep_other (C : BoundedFreeComplex R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) {i : ℕ} (h1 : i ≠ i₀) (h2 : i ≠ i₀ + 1)
    (f : C.idx i → R) :
    ∑ x : elimIdx C i₀ a₀ b₀ i, f x.1 = ∑ x : C.idx i, f x := by
  refine Finset.sum_nbij' (fun x => x.1)
    (fun x => ⟨x, elimKeep_other C.idx i₀ a₀ b₀ h1 h2 x⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- Schur-complement differential after eliminating `(a₀, b₀)` at degree `i₀`. -/
def elimDiff (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (i : ℕ) :
    Matrix (elimIdx C i₀ a₀ b₀ (i + 1)) (elimIdx C i₀ a₀ b₀ i) R :=
  fun r c =>
    if h : i = i₀ then
      let r' : C.idx (i₀ + 1) := (congrArg (· + 1) h) ▸ r.1
      let c' : C.idx i₀ := h ▸ c.1
      C.d i₀ r' c' - C.d i₀ r' b₀ * (↑u⁻¹ : R) * C.d i₀ a₀ c'
    else
      C.d i r.1 c.1

lemma elimDiff_i0 (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (r : elimIdx C i₀ a₀ b₀ (i₀ + 1)) (c : elimIdx C i₀ a₀ b₀ i₀) :
    elimDiff C i₀ a₀ b₀ u i₀ r c =
      C.d i₀ r.1 c.1 - C.d i₀ r.1 b₀ * (↑u⁻¹ : R) * C.d i₀ a₀ c.1 := by
  simp [elimDiff]

lemma elimDiff_ne (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) {i : ℕ} (hi : i ≠ i₀)
    (r : elimIdx C i₀ a₀ b₀ (i + 1)) (c : elimIdx C i₀ a₀ b₀ i) :
    elimDiff C i₀ a₀ b₀ u i r c = C.d i r.1 c.1 := by
  simp [elimDiff, hi]

/-- Schur-complement elimination of a unit entry `C.d i₀ a₀ b₀ = u` from `C`. -/
def elim (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) : BoundedFreeComplex R where
  bound := C.bound
  idx i := elimIdx C i₀ a₀ b₀ i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun x => (C.idx_empty i hi).false x.1⟩
  d := elimDiff C i₀ a₀ b₀ u
  d_sq i := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases h1 : i = i₀
    · subst h1
      have hne : i + 1 ≠ i := Nat.succ_ne_self i
      have hsq1 : (C.d (i + 1) * C.d i) r.1 c.1 = 0 := by
        rw [C.d_sq i]; rfl
      have hsq2 : (C.d (i + 1) * C.d i) r.1 b₀ = 0 := by
        rw [C.d_sq i]; rfl
      rw [Matrix.mul_apply, sum_split_elimKeep_i0_succ C i a₀ b₀] at hsq1 hsq2
      rw [hu] at hsq2
      have hterm : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          elimDiff C i a₀ b₀ u (i + 1) r a * elimDiff C i a₀ b₀ u i a c =
          (∑ a : elimIdx C i a₀ b₀ (i + 1), C.d (i + 1) r.1 a.1 * C.d i a.1 c.1) -
          (∑ a : elimIdx C i a₀ b₀ (i + 1), C.d (i + 1) r.1 a.1 * C.d i a.1 b₀) *
            ((↑u⁻¹ : R) * C.d i a₀ c.1) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [elimDiff_ne C i a₀ b₀ u hne, elimDiff_i0]
        ring
      rw [hterm]
      have hsum1 : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          C.d (i + 1) r.1 a.1 * C.d i a.1 c.1 = -(C.d (i + 1) r.1 a₀ * C.d i a₀ c.1) :=
        eq_neg_of_add_eq_zero_right hsq1
      have hsum2 : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          C.d (i + 1) r.1 a.1 * C.d i a.1 b₀ = -(C.d (i + 1) r.1 a₀ * (u : R)) :=
        eq_neg_of_add_eq_zero_right hsq2
      rw [hsum1, hsum2]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc -(C.d (i + 1) r.1 a₀ * C.d i a₀ c.1) -
            -(C.d (i + 1) r.1 a₀ * (u : R)) * ((↑u⁻¹ : R) * C.d i a₀ c.1)
          = C.d (i + 1) r.1 a₀ * (((u : R) * (↑u⁻¹ : R)) * C.d i a₀ c.1 - C.d i a₀ c.1) := by ring
        _ = 0 := by rw [huinv, one_mul, sub_self, mul_zero]
    · by_cases h2 : i + 1 = i₀
      · subst h2
        have hsq1 : (C.d (i + 1) * C.d i) r.1 c.1 = 0 := by
          rw [C.d_sq i]; rfl
        have hsq2 : (C.d (i + 1) * C.d i) a₀ c.1 = 0 := by
          rw [C.d_sq i]; rfl
        rw [Matrix.mul_apply, sum_split_elimKeep_i0 C (i + 1) a₀ b₀] at hsq1 hsq2
        rw [hu] at hsq2
        have hterm : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            elimDiff C (i + 1) a₀ b₀ u (i + 1) r b * elimDiff C (i + 1) a₀ b₀ u i b c =
            (∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1), C.d (i + 1) r.1 b.1 * C.d i b.1 c.1) -
            (C.d (i + 1) r.1 b₀ * (↑u⁻¹ : R)) *
              (∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1), C.d (i + 1) a₀ b.1 * C.d i b.1 c.1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [elimDiff_i0, elimDiff_ne C (i + 1) a₀ b₀ u h1]
          ring
        rw [hterm]
        have hsum1 : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            C.d (i + 1) r.1 b.1 * C.d i b.1 c.1 = -(C.d (i + 1) r.1 b₀ * C.d i b₀ c.1) :=
          eq_neg_of_add_eq_zero_right hsq1
        have hsum2 : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            C.d (i + 1) a₀ b.1 * C.d i b.1 c.1 = -((u : R) * C.d i b₀ c.1) :=
          eq_neg_of_add_eq_zero_right hsq2
        rw [hsum1, hsum2]
        have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
        calc -(C.d (i + 1) r.1 b₀ * C.d i b₀ c.1) -
              C.d (i + 1) r.1 b₀ * (↑u⁻¹ : R) * -((u : R) * C.d i b₀ c.1)
            = C.d (i + 1) r.1 b₀ * (((↑u⁻¹ : R) * (u : R)) * C.d i b₀ c.1 - C.d i b₀ c.1) := by ring
          _ = 0 := by rw [huinv, one_mul, sub_self, mul_zero]
      · have h3 : i + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
        have hsum : ∑ b : elimIdx C i₀ a₀ b₀ (i + 1),
            elimDiff C i₀ a₀ b₀ u (i + 1) r b * elimDiff C i₀ a₀ b₀ u i b c =
            ∑ b : C.idx (i + 1), C.d (i + 1) r.1 b * C.d i b c.1 := by
          trans (∑ b : elimIdx C i₀ a₀ b₀ (i + 1), C.d (i + 1) r.1 b.1 * C.d i b.1 c.1)
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [elimDiff_ne C i₀ a₀ b₀ u h2, elimDiff_ne C i₀ a₀ b₀ u h1]
          · exact sum_elimKeep_other C i₀ a₀ b₀ h2 h3 (fun b => C.d (i + 1) r.1 b * C.d i b c.1)
        rw [hsum, ← Matrix.mul_apply, C.d_sq i]
        rfl

lemma elim_totalRank_lt (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) :
    (C.elim i₀ a₀ b₀ u hu).totalRank < C.totalRank := by
  have hi0_le : i₀ + 1 ≤ C.bound := by
    by_contra hgt
    push Not at hgt
    exact (C.idx_empty (i₀ + 1) hgt).false a₀
  have hmem : i₀ ∈ Finset.range (C.bound + 1) := Finset.mem_range.mpr (by omega)
  have hle : ∀ i ∈ Finset.range (C.bound + 1),
      Fintype.card ((C.elim i₀ a₀ b₀ u hu).idx i) ≤ Fintype.card (C.idx i) := fun i _ =>
    Fintype.card_subtype_le _
  have hlt : Fintype.card ((C.elim i₀ a₀ b₀ u hu).idx i₀) < Fintype.card (C.idx i₀) := by
    apply Fintype.card_subtype_lt
    intro hkeep
    exact (elimKeep_i0 C.idx i₀ a₀ b₀ b₀).mp hkeep rfl
  exact Finset.sum_lt_sum hle ⟨i₀, hmem, hlt⟩

/-- Chain map `f : C → C.elim`. -/
def elimF (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (k : ℕ) (v : C.idx k → R) :
    elimIdx C i₀ a₀ b₀ k → R :=
  fun r =>
    if h : k = i₀ + 1 then
      v r.1 - C.d i₀ (h ▸ r.1) b₀ * (↑u⁻¹ : R) * v (h.symm ▸ a₀)
    else
      v r.1

/-- Chain map `g : C.elim → C`. -/
def elimG (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    C.idx k → R :=
  fun x =>
    if hk : elimKeep C.idx i₀ a₀ b₀ k x then
      w ⟨x, hk⟩
    else if h : k = i₀ then
      -(↑u⁻¹ : R) * ∑ c : elimIdx C i₀ a₀ b₀ i₀, C.d i₀ a₀ c.1 * w (h.symm ▸ c)
    else
      0

private lemma elimF_eq_i0_succ (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (v : C.idx (i₀ + 1) → R) (r : elimIdx C i₀ a₀ b₀ (i₀ + 1)) :
    elimF C i₀ a₀ b₀ u (i₀ + 1) v r =
      v r.1 - C.d i₀ r.1 b₀ * (↑u⁻¹ : R) * v a₀ := by
  simp [elimF]

private lemma elimF_eq_ne (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    {k : ℕ} (hk : k ≠ i₀ + 1) (v : C.idx k → R) (r : elimIdx C i₀ a₀ b₀ k) :
    elimF C i₀ a₀ b₀ u k v r = v r.1 := by
  simp [elimF, hk]

private lemma elimG_keep (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R)
    (x : C.idx k) (hx : elimKeep C.idx i₀ a₀ b₀ k x) :
    elimG C i₀ a₀ b₀ u k w x = w ⟨x, hx⟩ := by
  simp [elimG, hx]

private lemma elimG_b0 (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (w : elimIdx C i₀ a₀ b₀ i₀ → R) :
    elimG C i₀ a₀ b₀ u i₀ w b₀ =
      -(↑u⁻¹ : R) * ∑ c : elimIdx C i₀ a₀ b₀ i₀, C.d i₀ a₀ c.1 * w c := by
  have hnot : ¬ elimKeep C.idx i₀ a₀ b₀ i₀ b₀ := fun h => (elimKeep_i0 C.idx i₀ a₀ b₀ b₀).mp h rfl
  simp [elimG, hnot]

private lemma elimG_a0 (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (w : elimIdx C i₀ a₀ b₀ (i₀ + 1) → R) :
    elimG C i₀ a₀ b₀ u (i₀ + 1) w a₀ = 0 := by
  have hnot : ¬ elimKeep C.idx i₀ a₀ b₀ (i₀ + 1) a₀ :=
    fun h => (elimKeep_i0_succ C.idx i₀ a₀ b₀ a₀).mp h rfl
  simp [elimG, hnot]

private lemma elimF_zero (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (k : ℕ) :
    elimF C i₀ a₀ b₀ u k 0 = 0 := by
  ext r
  by_cases h : k = i₀ + 1
  · subst h; simp [elimF_eq_i0_succ]
  · simp [elimF_eq_ne C i₀ a₀ b₀ u h]

private lemma elimG_zero (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (k : ℕ) :
    elimG C i₀ a₀ b₀ u k 0 = 0 := by
  ext x
  simp only [elimG, Pi.zero_apply]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · rfl

private lemma elimF_elimG (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    elimF C i₀ a₀ b₀ u k (elimG C i₀ a₀ b₀ u k w) = w := by
  ext r
  by_cases h : k = i₀ + 1
  · subst h
    rw [elimF_eq_i0_succ, elimG_keep _ _ _ _ _ _ _ r.1 r.2, elimG_a0, mul_zero, sub_zero]
  · rw [elimF_eq_ne _ _ _ _ _ h, elimG_keep _ _ _ _ _ _ _ r.1 r.2]

private lemma elimF_comm (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    (k : ℕ) (v : C.idx k → R) :
    elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k v =
      elimF C i₀ a₀ b₀ u (k + 1) (C.d k *ᵥ v) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : k = i₀
  · subst h1
    rw [elimF_eq_i0_succ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      sum_split_elimKeep_i0 C k a₀ b₀, sum_split_elimKeep_i0 C k a₀ b₀, hu]
    have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    have hsum : ∑ c : elimIdx C k a₀ b₀ k,
        elimDiff C k a₀ b₀ u k r c * elimF C k a₀ b₀ u k v c =
        (∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
        C.d k r.1 b₀ * (↑u⁻¹ : R) *
          (∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [elimDiff_i0, elimF_eq_ne _ _ _ _ _ hne]
      ring
    rw [hsum]
    have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
    calc (∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            (∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1)
        = (C.d k r.1 b₀ * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            ((u : R) * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) +
          C.d k r.1 b₀ * (((↑u⁻¹ : R) * (u : R)) * v b₀ - v b₀) := by ring
      _ = (C.d k r.1 b₀ * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            ((u : R) * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) := by
          rw [huinv, one_mul, sub_self, mul_zero, add_zero]
  · by_cases h2 : k = i₀ + 1
    · subst h2
      have hne1 : i₀ + 1 ≠ i₀ := Nat.succ_ne_self i₀
      have hne2 : i₀ + 1 + 1 ≠ i₀ + 1 := Nat.succ_ne_self (i₀ + 1)
      rw [elimF_eq_ne _ _ _ _ _ hne2, Matrix.mulVec, dotProduct,
        sum_split_elimKeep_i0_succ C i₀ a₀ b₀]
      have hsq : (C.d (i₀ + 1) * C.d i₀) r.1 b₀ = 0 := by rw [C.d_sq i₀]; rfl
      rw [Matrix.mul_apply, sum_split_elimKeep_i0_succ C i₀ a₀ b₀, hu] at hsq
      have hsum_sq : ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1),
          C.d (i₀ + 1) r.1 a.1 * C.d i₀ a.1 b₀ = -(C.d (i₀ + 1) r.1 a₀ * (u : R)) :=
        eq_neg_of_add_eq_zero_right hsq
      have hterm : ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1),
          elimDiff C i₀ a₀ b₀ u (i₀ + 1) r a * elimF C i₀ a₀ b₀ u (i₀ + 1) v a =
          (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1) -
          (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * C.d i₀ a.1 b₀) *
            ((↑u⁻¹ : R) * v a₀) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [elimDiff_ne C i₀ a₀ b₀ u hne1, elimF_eq_i0_succ]
        ring
      rw [hterm, hsum_sq]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1) -
            -(C.d (i₀ + 1) r.1 a₀ * (u : R)) * ((↑u⁻¹ : R) * v a₀)
          = C.d (i₀ + 1) r.1 a₀ * (((u : R) * (↑u⁻¹ : R)) * v a₀) +
            ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1 := by ring
        _ = C.d (i₀ + 1) r.1 a₀ * v a₀ +
            ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1 := by
            rw [huinv, one_mul]
    · have hne_succ : k + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
      rw [elimF_eq_ne _ _ _ _ _ hne_succ, Matrix.mulVec, dotProduct]
      trans (∑ c : elimIdx C i₀ a₀ b₀ k, C.d k r.1 c.1 * v c.1)
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [elimDiff_ne C i₀ a₀ b₀ u h1, elimF_eq_ne _ _ _ _ _ h2]
      · exact sum_elimKeep_other C i₀ a₀ b₀ h1 h2 (fun c => C.d k r.1 c * v c)

private lemma elimG_comm (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    C.d k *ᵥ elimG C i₀ a₀ b₀ u k w =
      elimG C i₀ a₀ b₀ u (k + 1) (elimDiff C i₀ a₀ b₀ u k *ᵥ w) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : k = i₀
  · subst h1
    rw [sum_split_elimKeep_i0 C k a₀ b₀, elimG_b0]
    have hsum : ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * elimG C k a₀ b₀ u k w c.1 =
        ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c := by
      refine Finset.sum_congr rfl fun c _ => by rw [elimG_keep _ _ _ _ _ _ _ c.1 c.2]
    rw [hsum]
    by_cases hra : r = a₀
    · rcases hra with rfl
      rw [elimG_a0, hu]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc (u : R) * (-(↑u⁻¹ : R) * ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c) +
            ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c
          = (1 - (u : R) * (↑u⁻¹ : R)) *
            ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c := by ring
        _ = 0 := by rw [huinv, sub_self, zero_mul]
    · have hkeep : elimKeep C.idx k a₀ b₀ (k + 1) r := (elimKeep_i0_succ C.idx k a₀ b₀ r).mpr hra
      rw [elimG_keep _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
      calc C.d k r b₀ * (-(↑u⁻¹ : R) * ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * w c) +
            ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c
          = (∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c) -
            (∑ c : elimIdx C k a₀ b₀ k, C.d k r b₀ * (↑u⁻¹ : R) * C.d k a₀ c.1 * w c) := by
            have : ∀ c : elimIdx C k a₀ b₀ k,
                C.d k r b₀ * (↑u⁻¹ : R) * C.d k a₀ c.1 * w c =
                (C.d k r b₀ * (↑u⁻¹ : R)) * (C.d k a₀ c.1 * w c) := fun _ => by ring
            simp_rw [this, ← Finset.mul_sum]
            ring
        _ = ∑ c : elimIdx C k a₀ b₀ k,
            elimDiff C k a₀ b₀ u k ⟨r, hkeep⟩ c * w c := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [elimDiff_i0]
            ring
  · by_cases h2 : k = i₀ + 1
    · subst h2
      have hne1 : i₀ + 1 ≠ i₀ := Nat.succ_ne_self i₀
      have hkeep : elimKeep C.idx i₀ a₀ b₀ (i₀ + 1 + 1) r :=
        elimKeep_other C.idx i₀ a₀ b₀ (by omega) (by omega) r
      rw [sum_split_elimKeep_i0_succ C i₀ a₀ b₀, elimG_a0, mul_zero, zero_add,
        elimG_keep _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [elimG_keep _ _ _ _ _ _ _ a.1 a.2, elimDiff_ne C i₀ a₀ b₀ u hne1]
    · have hsum_lhs : ∑ c : C.idx k, C.d k r c * elimG C i₀ a₀ b₀ u k w c =
          ∑ c : elimIdx C i₀ a₀ b₀ k, C.d k r c.1 * w c := by
        rw [← sum_elimKeep_other C i₀ a₀ b₀ h1 h2]
        refine Finset.sum_congr rfl fun c _ => by rw [elimG_keep _ _ _ _ _ _ _ c.1 c.2]
      rw [hsum_lhs]
      by_cases h3 : k + 1 = i₀
      · subst h3
        by_cases hrb : r = b₀
        · rcases hrb with rfl
          rw [elimG_b0]
          have hrhs : -(↑u⁻¹ : R) *
              ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
                C.d (k + 1) a₀ c'.1 * (elimDiff C (k + 1) a₀ r u k *ᵥ w) c' =
              ∑ c : elimIdx C (k + 1) a₀ r k,
                (-(↑u⁻¹ : R) * ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
                  C.d (k + 1) a₀ c'.1 * C.d k c'.1 c.1) * w c := by
            simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [elimDiff_ne C (k + 1) a₀ r u h1]
            ring
          rw [hrhs]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hsq : (C.d (k + 1) * C.d k) a₀ c.1 = 0 := by rw [C.d_sq k]; rfl
          rw [Matrix.mul_apply, sum_split_elimKeep_i0 C (k + 1) a₀ r, hu] at hsq
          have hsum_sq : ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
              C.d (k + 1) a₀ c'.1 * C.d k c'.1 c.1 = -((u : R) * C.d k r c.1) :=
            eq_neg_of_add_eq_zero_right hsq
          rw [hsum_sq]
          have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
          calc C.d k r c.1 * w c
              = ((↑u⁻¹ : R) * (u : R)) * C.d k r c.1 * w c := by rw [huinv, one_mul]
            _ = (-(↑u⁻¹ : R) * -((u : R) * C.d k r c.1)) * w c := by ring
        · have hkeep : elimKeep C.idx (k + 1) a₀ b₀ (k + 1) r :=
            (elimKeep_i0 C.idx (k + 1) a₀ b₀ r).mpr hrb
          rw [elimG_keep _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [elimDiff_ne C (k + 1) a₀ b₀ u h1]
      · have hne_succ : k + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
        have hkeep : elimKeep C.idx i₀ a₀ b₀ (k + 1) r :=
          elimKeep_other C.idx i₀ a₀ b₀ h3 hne_succ r
        rw [elimG_keep _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [elimDiff_ne C i₀ a₀ b₀ u h1]

private lemma elim_cycle_sub_gf_isBdry (C : BoundedFreeComplex R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    {k : ℕ} {v : C.idx k → R} (hv : C.d k *ᵥ v = 0) :
    C.IsBdry k (v - elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k v)) := by
  by_cases h1 : k = i₀
  · subst h1
    have heq : v - elimG C k a₀ b₀ u k (elimF C k a₀ b₀ u k v) = 0 := by
      ext x
      rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
      by_cases hxb : x = b₀
      · rcases hxb with rfl
        rw [elimG_b0]
        have h0 : (C.d k *ᵥ v) a₀ = 0 := by rw [hv]; rfl
        rw [Matrix.mulVec, dotProduct, sum_split_elimKeep_i0 C k a₀ x, hu] at h0
        have hsum_v : ∑ c : elimIdx C k a₀ x k,
            C.d k a₀ c.1 * elimF C k a₀ x u k v c = -((u : R) * v x) := by
          trans (∑ c : elimIdx C k a₀ x k, C.d k a₀ c.1 * v c.1)
          · refine Finset.sum_congr rfl fun c _ => by rw [elimF_eq_ne _ _ _ _ _ hne]
          · exact eq_neg_of_add_eq_zero_right h0
        rw [hsum_v]
        have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
        calc v x = ((↑u⁻¹ : R) * (u : R)) * v x := by rw [huinv, one_mul]
          _ = -(↑u⁻¹ : R) * -((u : R) * v x) := by ring
      · have hkeep : elimKeep C.idx k a₀ b₀ k x := (elimKeep_i0 C.idx k a₀ b₀ x).mpr hxb
        rw [elimG_keep _ _ _ _ _ _ _ x hkeep, elimF_eq_ne _ _ _ _ _ hne]
    rw [heq]
    exact C.isBdry_zero k
  · by_cases h2 : k = i₀ + 1
    · subst h2
      let y : C.idx i₀ → R := fun b => if b = b₀ then (↑u⁻¹ : R) * v a₀ else 0
      refine ⟨y, ?_⟩
      ext a
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b₀]
      · simp only [y, ite_eq_left rfl, Pi.sub_apply]
        by_cases haa : a = a₀
        · rcases haa with rfl
          rw [elimG_a0, sub_zero, hu, ← mul_assoc, Units.mul_inv, one_mul]
        · have hkeep : elimKeep C.idx i₀ a₀ b₀ (i₀ + 1) a :=
            (elimKeep_i0_succ C.idx i₀ a₀ b₀ a).mpr haa
          rw [elimG_keep _ _ _ _ _ _ _ a hkeep, elimF_eq_i0_succ]
          ring
      · intro b _ hb; simp [y, hb]
      · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
    · have heq : v - elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k v) = 0 := by
        ext x
        have hkeep : elimKeep C.idx i₀ a₀ b₀ k x := elimKeep_other C.idx i₀ a₀ b₀ h1 h2 x
        rw [Pi.sub_apply, Pi.zero_apply, elimG_keep _ _ _ _ _ _ _ x hkeep,
          elimF_eq_ne _ _ _ _ _ h2, sub_self]
      rw [heq]
      exact C.isBdry_zero k

lemma elim_hasNonzeroH_iff (C : BoundedFreeComplex R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) (k : ℕ) :
    C.HasNonzeroH k ↔ (C.elim i₀ a₀ b₀ u hu).HasNonzeroH k := by
  constructor
  · rintro ⟨x, hx_cyc, hx_nb⟩
    refine ⟨elimF C i₀ a₀ b₀ u k x, ?_, ?_⟩
    · change elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k x = 0
      rw [elimF_comm C i₀ a₀ b₀ u hu, hx_cyc, elimF_zero]
    · intro hbdry'
      apply hx_nb
      have hsub := elim_cycle_sub_gf_isBdry C i₀ a₀ b₀ u hu hx_cyc
      have hgf : C.IsBdry k (elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k x)) := by
        cases k with
        | zero =>
          change elimF C i₀ a₀ b₀ u 0 x = 0 at hbdry'
          change elimG C i₀ a₀ b₀ u 0 (elimF C i₀ a₀ b₀ u 0 x) = 0
          rw [hbdry', elimG_zero]
        | succ k =>
          rcases hbdry' with ⟨y', hy'⟩
          let y'' : elimIdx C i₀ a₀ b₀ k → R := y'
          have hy'' : elimDiff C i₀ a₀ b₀ u k *ᵥ y'' = elimF C i₀ a₀ b₀ u (k + 1) x := hy'
          refine ⟨elimG C i₀ a₀ b₀ u k y'', ?_⟩
          rw [elimG_comm C i₀ a₀ b₀ u hu k y'', hy'']
      have hadd := C.isBdry_add hsub hgf
      simpa [sub_add_cancel] using hadd
  · rintro ⟨x', hx'_cyc, hx'_nb⟩
    let x'' : elimIdx C i₀ a₀ b₀ k → R := x'
    have hx''_cyc : elimDiff C i₀ a₀ b₀ u k *ᵥ x'' = 0 := hx'_cyc
    refine ⟨elimG C i₀ a₀ b₀ u k x'', ?_, ?_⟩
    · rw [elimG_comm C i₀ a₀ b₀ u hu k x'', hx''_cyc, elimG_zero]
    · intro hbdry
      apply hx'_nb
      cases k with
      | zero =>
        change elimG C i₀ a₀ b₀ u 0 x'' = 0 at hbdry
        change x'' = 0
        rw [← elimF_elimG C i₀ a₀ b₀ u 0 x'', hbdry, elimF_zero]
      | succ k =>
        rcases hbdry with ⟨y, hy⟩
        refine ⟨elimF C i₀ a₀ b₀ u k y, ?_⟩
        change elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k y = x''
        rw [elimF_comm C i₀ a₀ b₀ u hu k y, hy, elimF_elimG]

lemma elim_map_hasNonzeroH_iff {S : Type*} [CommRing S] (φ : R →+* S)
    (C : BoundedFreeComplex R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) (k : ℕ) :
    ((C.elim i₀ a₀ b₀ u hu).map φ).HasNonzeroH k ↔
      ((C.map φ).elim i₀ a₀ b₀ (Units.map φ.toMonoidHom u)
        (by change φ (C.d i₀ a₀ b₀) = φ (u : R); rw [hu])).HasNonzeroH k := by
  refine hasNonzeroH_of_eq_d (R := S)
    (C₁ := (C.elim i₀ a₀ b₀ u hu).map φ)
    (C₂ := (C.map φ).elim i₀ a₀ b₀ (Units.map φ.toMonoidHom u)
      (by change φ (C.d i₀ a₀ b₀) = φ (u : R); rw [hu]))
    rfl ?_
  intro i r c
  let r' : elimIdx C i₀ a₀ b₀ (i + 1) := r
  let c' : elimIdx C i₀ a₀ b₀ i := c
  let r'' : elimIdx (C.map φ) i₀ a₀ b₀ (i + 1) := r
  let c'' : elimIdx (C.map φ) i₀ a₀ b₀ i := c
  change φ (elimDiff C i₀ a₀ b₀ u i r' c') =
    elimDiff (C.map φ) i₀ a₀ b₀ (Units.map φ.toMonoidHom u) i r'' c''
  by_cases hi : i = i₀
  · subst hi
    rw [elimDiff_i0 C i a₀ b₀ u r' c',
        elimDiff_i0 (C.map φ) i a₀ b₀ (Units.map φ.toMonoidHom u) r'' c'',
        map_sub, map_mul, map_mul]
    rfl
  · rw [elimDiff_ne C i₀ a₀ b₀ u hi r' c',
        elimDiff_ne (C.map φ) i₀ a₀ b₀ (Units.map φ.toMonoidHom u) hi r'' c'']
    rfl

end SchurElim

end BoundedFreeComplex

/-- Lemma 4 (local case): Over a local ring, nonzero cohomology of a bounded free complex
    persists upon passing to the residue field. -/
theorem lemma4_local {R : Type*} [CommRing R] [IsLocalRing R]
    (C : BoundedFreeComplex R) (k : ℕ)
    (hC : C.HasNonzeroH k) :
    (C.map (IsLocalRing.residue R)).HasNonzeroH k := by
  suffices ∀ N : ℕ, ∀ C : BoundedFreeComplex R, C.totalRank = N →
      C.HasNonzeroH k → (C.map (IsLocalRing.residue R)).HasNonzeroH k from
    this C.totalRank C rfl hC
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro C hN hH
    by_cases hunit : ∃ (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀), IsUnit (C.d i₀ a₀ b₀)
    · rcases hunit with ⟨i₀, a₀, b₀, u, hu⟩
      let C' := C.elim i₀ a₀ b₀ u hu.symm
      have hlt : C'.totalRank < N := hN ▸ C.elim_totalRank_lt i₀ a₀ b₀ u hu.symm
      have hH' : C'.HasNonzeroH k := (C.elim_hasNonzeroH_iff i₀ a₀ b₀ u hu.symm k).mp hH
      have hres' : (C'.map (IsLocalRing.residue R)).HasNonzeroH k :=
        ih C'.totalRank hlt C' rfl hH'
      have hu' : (C.map (IsLocalRing.residue R)).d i₀ a₀ b₀ =
          ((Units.map (IsLocalRing.residue R).toMonoidHom u :
            (IsLocalRing.ResidueField R)ˣ) : IsLocalRing.ResidueField R) := by
        change IsLocalRing.residue R (C.d i₀ a₀ b₀) = IsLocalRing.residue R (u : R)
        rw [hu.symm]
      have hres_elim : ((C.map (IsLocalRing.residue R)).elim i₀ a₀ b₀
          (Units.map (IsLocalRing.residue R).toMonoidHom u) hu').HasNonzeroH k :=
        (C.elim_map_hasNonzeroH_iff (IsLocalRing.residue R) i₀ a₀ b₀ u hu.symm k).mp hres'
      exact ((C.map (IsLocalRing.residue R)).elim_hasNonzeroH_iff i₀ a₀ b₀
        (Units.map (IsLocalRing.residue R).toMonoidHom u) hu' k).mpr hres_elim
    · push Not at hunit
      have hd0 : ∀ i, (C.map (IsLocalRing.residue R)).d i = 0 := by
        intro i
        ext a b
        change IsLocalRing.residue R (C.d i a b) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        by_contra hnot
        exact hunit i a b (IsLocalRing.notMem_maximalIdeal.mp hnot)
      rcases hH with ⟨x, _, hx_nb⟩
      have hxne : x ≠ 0 := fun h0 => hx_nb (h0 ▸ C.isBdry_zero k)
      have hex : ∃ c₀ : C.idx k, x c₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hxne (funext hall)
      rcases hex with ⟨c₀, _⟩
      let c₀' : (C.map (IsLocalRing.residue R)).idx k := c₀
      let e : (C.map (IsLocalRing.residue R)).idx k → IsLocalRing.ResidueField R :=
        fun c => if c = c₀' then 1 else 0
      refine ⟨e, ?_, ?_⟩
      · rw [hd0 k, Matrix.zero_mulVec]
      · intro hbdry
        have he1 : e c₀' = 1 := ite_eq_left rfl
        cases k with
        | zero =>
          change e = 0 at hbdry
          have h0 : e c₀' = 0 := congrFun hbdry c₀'
          exact one_ne_zero (he1.symm.trans h0)
        | succ k =>
          rcases hbdry with ⟨y, hy⟩
          rw [hd0 k, Matrix.zero_mulVec] at hy
          have h0 : e c₀' = 0 := (congrFun hy c₀').symm
          exact one_ne_zero (he1.symm.trans h0)

/-- Existence of a prime ideal containing `J` and avoiding `f`, given `∀ k, f^k ∉ J`. -/
lemma exists_prime_of_pow_not_mem {R : Type*} [CommRing R] (J : Ideal R) (f : R)
    (hf : ∀ k : ℕ, f ^ k ∉ J) :
    ∃ P : Ideal R, P.IsPrime ∧ J ≤ P ∧ f ∉ P := by
  have hdisj : Disjoint (J : Set R) (Submonoid.powers f : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxJ ⟨k, rfl⟩
    exact hf k hxJ
  obtain ⟨P, hP, hJP, hPdisj⟩ := Ideal.exists_le_prime_disjoint J (Submonoid.powers f) hdisj
  refine ⟨P, hP, hJP, ?_⟩
  intro hfP
  exact Set.disjoint_left.mp hPdisj hfP ⟨1, pow_one f⟩

/-! #### Bridge from `ExtMod` weighted Koszul complex to `BoundedFreeComplex` -/

section KoszulBridge

private def extBasisVec {R : Type*} [CommRing R] {m n : ℕ}
    (q : Finset (Fin m) × Finset (Fin n)) : ExtMod R m n :=
  fun q' => if q' = q then 1 else 0

private lemma mapExt_extBasisVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n : ℕ} (q : Finset (Fin m) × Finset (Fin n)) :
    ExtMod.mapExt φ (extBasisVec q) = extBasisVec q := by
  ext q'
  simp only [ExtMod.mapExt_apply, extBasisVec]
  split_ifs <;> simp

private abbrev strandIdx (m n p r i : ℕ) : Type :=
  { q : Finset (Fin m) × Finset (Fin n) //
      ExtMod.elemWeight p q.1 q.2 = (r : ℤ) + (i : ℤ) * (p : ℤ) }

private def embedStrand {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) : ExtMod R m n :=
  fun q =>
    if hq : ExtMod.elemWeight p q.1 q.2 = (r : ℤ) + (i : ℤ) * (p : ℤ) then
      v ⟨q, hq⟩
    else 0

private def projStrand {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (x : ExtMod R m n) : strandIdx m n p r i → R :=
  fun q => x q.1

private lemma embedStrand_isWeight {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    ExtMod.IsWeight p ((r : ℤ) + (i : ℤ) * (p : ℤ)) (embedStrand p r i v) := by
  intro S I hne
  simp [embedStrand, hne]

private lemma projStrand_embedStrand {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    projStrand p r i (embedStrand p r i v) = v := by
  ext ⟨q, hq⟩
  simp [projStrand, embedStrand, hq]

private lemma embedStrand_projStrand {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    {x : ExtMod R m n} (hx : ExtMod.IsWeight p ((r : ℤ) + (i : ℤ) * (p : ℤ)) x) :
    embedStrand p r i (projStrand p r i x) = x := by
  ext ⟨S, I⟩
  simp only [embedStrand, projStrand]
  split_ifs with hq
  · rfl
  · exact (hx S I hq).symm

private lemma embedStrand_eq_sum {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    embedStrand p r i v = ∑ q : strandIdx m n p r i, v q • extBasisVec q.1 := by
  ext q'
  rw [Finset.sum_apply]
  simp only [embedStrand, Pi.smul_apply, smul_eq_mul, extBasisVec]
  by_cases hq' : ExtMod.elemWeight p q'.1 q'.2 = (r : ℤ) + (i : ℤ) * (p : ℤ)
  · rw [dite_eq_left hq']
    rw [Finset.sum_eq_single (⟨q', hq'⟩ : strandIdx m n p r i)]
    · simp
    · intro b _ hne
      have hval : q' ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right hq']
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hval : q' ≠ b.1 := fun h => hq' (h ▸ b.2)
    simp [hval]

private def koszulStrandMatrix {R : Type*} [CommRing R] {m n : ℕ}
    (p r : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ) :
    Matrix (strandIdx m n p r (i + 1)) (strandIdx m n p r i) R :=
  fun q₁ q₂ => ExtMod.koszulDiff p u τ (extBasisVec q₂.1) q₁.1

private lemma koszulStrandMatrix_mulVec {R : Type*} [CommRing R] {m n p r : ℕ}
    (hp : 1 ≤ p) (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ)
    (v : strandIdx m n p r i → R) :
    embedStrand p r (i + 1) (koszulStrandMatrix p r u τ i *ᵥ v) =
      ExtMod.koszulDiff p u τ (embedStrand p r i v) := by
  have hwt : ExtMod.IsWeight p ((r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p : ℤ))
      (ExtMod.koszulDiff p u τ (embedStrand p r i v)) := by
    have h1 := ExtMod.koszulDiff_isWeight hp u τ (embedStrand_isWeight p r i v)
    have heq : (r : ℤ) + (i : ℤ) * (p : ℤ) + (p : ℤ) = (r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p : ℤ) := by
      push_cast; ring
    rwa [heq] at h1
  rw [← embedStrand_projStrand p r (i + 1) hwt]
  congr 1
  ext q₁
  rw [Matrix.mulVec, dotProduct, projStrand, embedStrand_eq_sum p r i v, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

private def koszulStrandComplex {R : Type*} [CommRing R] {m n p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : 2 < p) (r : ℕ)
    (u : Fin n → Fin m → R) (τ : Fin n → R) : BoundedFreeComplex R where
  bound := 2 * m + p * n
  idx i := strandIdx m n p r i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun ⟨⟨S, I⟩, hwt⟩ => by
    dsimp only at hwt
    unfold ExtMod.elemWeight at hwt
    have hS : S.card ≤ m := Finset.card_le_univ S |>.trans (by simp)
    have hI : I.card ≤ n := Finset.card_le_univ I |>.trans (by simp)
    have h1 : (p : ℤ) * (I.card : ℤ) ≤ (p : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hI) (Int.natCast_nonneg p)
    have h2 : ((p : ℤ) - 2) * (I.card : ℤ) ≤ (p : ℤ) * (I.card : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg I.card)
    have h3 : (i : ℤ) ≤ (i : ℤ) * (p : ℤ) := by nlinarith
    have h4 : (2 * m + p * n : ℕ) < i := hi
    have h5 : (2 : ℤ) * (m : ℤ) + (p : ℤ) * (n : ℤ) < (i : ℤ) := by
      exact_mod_cast h4
    omega⟩
  d i := koszulStrandMatrix p r u τ i
  d_sq i := by
    ext q₀ q₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    let v : strandIdx m n p r i → R := fun q => if q = q₂ then 1 else 0
    have hemb : embedStrand p r i v = extBasisVec q₂.1 := by
      ext q'
      simp only [embedStrand, extBasisVec, v]
      by_cases hq' : q' = q₂.1
      · subst hq'
        rw [dite_eq_left q₂.2, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hq']
        split_ifs with hw hsub
        · exact absurd (congrArg Subtype.val hsub) hq'
        · rfl
        · rfl
    have h0 : ExtMod.koszulDiff p u τ (ExtMod.koszulDiff p u τ (embedStrand p r i v)) = 0 :=
      ExtMod.koszulDiff_sq hp u τ _
    rw [← koszulStrandMatrix_mulVec hp.one_le u τ i v,
        ← koszulStrandMatrix_mulVec hp.one_le u τ (i + 1)] at h0
    have h0' := congrFun (congrArg (projStrand p r (i + 2)) h0) q₀
    rw [projStrand_embedStrand, projStrand] at h0'
    change (koszulStrandMatrix p r u τ (i + 1) *ᵥ (koszulStrandMatrix p r u τ i *ᵥ v)) q₀ = 0 at h0'
    rw [Matrix.mulVec_mulVec] at h0'
    rw [← h0', Matrix.mulVec, dotProduct, Finset.sum_eq_single q₂]
    · simp [v, Matrix.mul_apply]
    · intro b _ hne; simp [v, hne]
    · intro hnot; exact absurd (Finset.mem_univ q₂) hnot

private lemma koszulStrandComplex_map_d {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n p : ℕ} [CharP R p] (hp : p.Prime) (hp2 : 2 < p) (r : ℕ)
    (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ) :
    ((koszulStrandComplex hp hp2 r u τ).map φ).d i =
      koszulStrandMatrix p r (fun j a => φ (u j a)) (fun j => φ (τ j)) i := by
  ext q₁ q₂
  change φ (ExtMod.koszulDiff p u τ (extBasisVec q₂.1) q₁.1) =
    ExtMod.koszulDiff p (fun j a => φ (u j a)) (fun j => φ (τ j)) (extBasisVec q₂.1) q₁.1
  have h1 := congrFun (ExtMod.mapExt_koszulDiff φ p u τ (extBasisVec q₂.1)) q₁.1
  simpa only [ExtMod.mapExt_apply, mapExt_extBasisVec] using h1

private lemma elemWeight_nonneg {m n p : ℕ} (hp2 : 2 < p)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    0 ≤ ExtMod.elemWeight p S I := by
  unfold ExtMod.elemWeight
  have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
  nlinarith [Nat.cast_nonneg (α := ℤ) S.card, Nat.cast_nonneg (α := ℤ) I.card]

private lemma eq_zero_of_isWeight_neg {R : Type*} [CommRing R] {m n p : ℕ} (hp2 : 2 < p)
    {h : ℤ} (hneg : h < 0) {x : ExtMod R m n} (hx : ExtMod.IsWeight p h x) :
    x = 0 := by
  ext ⟨S, I⟩
  exact hx S I (ne_of_gt (lt_of_lt_of_le hneg (elemWeight_nonneg hp2 S I)))

end KoszulBridge

/-- Lemma 4 (Main Bridge Theorem): For a weight-`h` cycle `z` whose cohomology annihilator
    ideal is contained in a prime ideal `P`, the weighted Koszul complex over the residue field
    `κ(P)` has nonzero cohomology in weight `h`. -/
theorem lemma4_prime_fiber {R : Type*} [CommRing R] {m n p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → R) (τ : Fin n → R)
    (h : ℤ) (z : ExtMod R m n)
    (hz : IsCycle p (ExtMod.koszulDiff p u τ) h z)
    (P : Ideal R) [P.IsPrime]
    (hAnn : cohomAnn p (ExtMod.koszulDiff p u τ) h z ≤ P) :
    let ψ : R →+* IsLocalRing.ResidueField (Localization.AtPrime P) :=
      (IsLocalRing.residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P))
    HasNonzeroCohom p
      (ExtMod.koszulDiff p (fun i a => ψ (u i a)) (fun i => ψ (τ i))) h := by
  intro ψ
  have hh_nonneg : 0 ≤ h := by
    by_contra hlt
    push Not at hlt
    have hz0 : z = 0 := eq_zero_of_isWeight_neg hp2 hlt hz.1
    have h1mem : (1 : R) ∈ P := by
      apply hAnn
      rw [mem_cohomAnn, one_smul, hz0]
      exact IsBoundary.zero
    exact (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h1mem isUnit_one)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = h.toNat % p := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : ℕ, k₀ = h.toNat / p := ⟨_, rfl⟩
  have hr_lt : r < p := hr_def ▸ Nat.mod_lt _ hp.pos
  have hh_eq : h = (r : ℤ) + (k₀ : ℤ) * (p : ℤ) := by
    have hdiv : r + k₀ * p = h.toNat := by
      rw [hr_def, hk₀_def]
      have := Nat.div_add_mod h.toNat p
      linarith
    have hto : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh_nonneg
    have hdivZ : (r : ℤ) + (k₀ : ℤ) * (p : ℤ) = (h.toNat : ℤ) := by exact_mod_cast hdiv
    linarith
  let C : BoundedFreeComplex R := koszulStrandComplex hp hp2 r u τ
  let ι : R →+* Localization.AtPrime P := algebraMap R (Localization.AtPrime P)
  let C_loc : BoundedFreeComplex (Localization.AtPrime P) := C.map ι
  -- Step 1: `C_loc` has nonzero cohomology in degree `k₀`.
  have hloc : C_loc.HasNonzeroH k₀ := by
    let x₀ : strandIdx m n p r k₀ → R := projStrand p r k₀ z
    have hz_wt : ExtMod.IsWeight p ((r : ℤ) + (k₀ : ℤ) * (p : ℤ)) z := hh_eq ▸ hz.1
    have hx₀_emb : embedStrand p r k₀ x₀ = z := embedStrand_projStrand p r k₀ hz_wt
    have hx₀_cyc : koszulStrandMatrix p r u τ k₀ *ᵥ x₀ = 0 := by
      have h1 := koszulStrandMatrix_mulVec hp.one_le u τ k₀ x₀
      rw [hx₀_emb, hz.2] at h1
      have h2 := congrArg (projStrand p r (k₀ + 1)) h1
      rw [projStrand_embedStrand] at h2
      exact h2
    let x_loc : strandIdx m n p r k₀ → Localization.AtPrime P := fun q => ι (x₀ q)
    refine ⟨x_loc, ?_, ?_⟩
    · change (koszulStrandMatrix p r u τ k₀).map ι *ᵥ (fun q => ι (x₀ q)) = 0
      rw [BoundedFreeComplex.matrix_map_mulVec, hx₀_cyc]
      ext q; simp
    · intro hbdry
      cases k₀ with
      | zero =>
        change x_loc = 0 at hbdry
        have hzero : ∀ q : strandIdx m n p r 0, ∃ s : P.primeCompl, (s : R) * x₀ q = 0 := by
          intro q
          have hq : ι (x₀ q) = 0 := congrFun hbdry q
          exact (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp hq
        let sq : strandIdx m n p r 0 → P.primeCompl := fun q => Classical.choose (hzero q)
        have hsq : ∀ q, (sq q : R) * x₀ q = 0 := fun q => Classical.choose_spec (hzero q)
        let s : P.primeCompl := ∏ q : strandIdx m n p r 0, sq q
        have hsz : (s : R) • z = 0 := by
          rw [← hx₀_emb]
          ext q'
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, embedStrand]
          split_ifs with hq'
          · let q : strandIdx m n p r 0 := ⟨q', hq'⟩
            have hmem : q ∈ (Finset.univ : Finset (strandIdx m n p r 0)) := Finset.mem_univ q
            have hprod : (s : R) =
                (sq q : R) * ∏ q'' ∈ Finset.univ.erase q, (sq q'' : R) := by
              change P.primeCompl.subtype (∏ q'' : strandIdx m n p r 0, sq q'') = _
              rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
              rfl
            rw [hprod, mul_right_comm, hsq q, zero_mul]
          · rw [mul_zero]
        have hsmem : (s : R) ∈ P := by
          apply hAnn
          rw [mem_cohomAnn, hsz]
          exact IsBoundary.zero
        exact s.2 hsmem
      | succ k =>
        rcases hbdry with ⟨y_loc_raw, hy_loc_raw⟩
        let y_loc : strandIdx m n p r k → Localization.AtPrime P := y_loc_raw
        have hy_loc : (koszulStrandMatrix p r u τ k).map ι *ᵥ y_loc = x_loc := hy_loc_raw
        have hsurj : ∀ q : strandIdx m n p r k,
            ∃ p_q : R × P.primeCompl, y_loc q * ι p_q.2 = ι p_q.1 :=
          fun q => IsLocalization.surj P.primeCompl (y_loc q)
        let num : strandIdx m n p r k → R := fun q => (Classical.choose (hsurj q)).1
        let den : strandIdx m n p r k → P.primeCompl := fun q => (Classical.choose (hsurj q)).2
        have hspec : ∀ q, y_loc q * ι (den q) = ι (num q) :=
          fun q => Classical.choose_spec (hsurj q)
        let t : P.primeCompl := ∏ q : strandIdx m n p r k, den q
        let y_R : strandIdx m n p r k → R := fun q =>
          num q * ∏ q' ∈ Finset.univ.erase q, (den q' : R)
        have hy_R_map : ∀ q, ι (y_R q) = ι (t : R) * y_loc q := by
          intro q
          have hmem : q ∈ (Finset.univ : Finset (strandIdx m n p r k)) := Finset.mem_univ q
          have ht : (t : R) = (den q : R) * ∏ q' ∈ Finset.univ.erase q, (den q' : R) := by
            change P.primeCompl.subtype (∏ q' : strandIdx m n p r k, den q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          simp only [y_R, map_mul, ht]
          calc ι (num q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R))
              = (y_loc q * ι (den q)) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) := by
                rw [hspec q]
            _ = ι (den q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) * y_loc q := by ring
        have hdiff_zero : ∀ q₁ : strandIdx m n p r (k + 1),
            ∃ s_q : P.primeCompl,
              (s_q : R) * ((koszulStrandMatrix p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
          intro q₁
          apply (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp
          rw [map_sub, map_mul]
          have h1 : ι ((koszulStrandMatrix p r u τ k *ᵥ y_R) q₁) =
              ((koszulStrandMatrix p r u τ k).map ι *ᵥ (fun q => ι (y_R q))) q₁ := by
            rw [BoundedFreeComplex.matrix_map_mulVec]
          rw [h1]
          have h2 : (fun q => ι (y_R q)) = ι (t : R) • y_loc := by
            ext q; exact hy_R_map q
          rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have h3 : ((koszulStrandMatrix p r u τ k).map ι *ᵥ y_loc) q₁ = x_loc q₁ :=
            congrFun hy_loc q₁
          rw [h3]
          exact sub_self _
        let sq : strandIdx m n p r (k + 1) → P.primeCompl :=
          fun q₁ => Classical.choose (hdiff_zero q₁)
        have hsq : ∀ q₁, (sq q₁ : R) *
            ((koszulStrandMatrix p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 :=
          fun q₁ => Classical.choose_spec (hdiff_zero q₁)
        let s : P.primeCompl := ∏ q₁ : strandIdx m n p r (k + 1), sq q₁
        have hsy : koszulStrandMatrix p r u τ k *ᵥ ((s : R) • y_R) =
            ((s * t : P.primeCompl) : R) • x₀ := by
          ext q₁
          rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              Submonoid.coe_mul]
          have hmem : q₁ ∈ (Finset.univ : Finset (strandIdx m n p r (k + 1))) := Finset.mem_univ q₁
          have hs : (s : R) = (sq q₁ : R) * ∏ q' ∈ Finset.univ.erase q₁, (sq q' : R) := by
            change P.primeCompl.subtype (∏ q' : strandIdx m n p r (k + 1), sq q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          have heq0 : (s : R) *
              ((koszulStrandMatrix p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
            rw [hs, mul_right_comm, hsq q₁, zero_mul]
          rw [mul_sub, sub_eq_zero] at heq0
          rw [heq0, mul_assoc]
        have hbdry_R : IsBoundary p (ExtMod.koszulDiff p u τ) h
            (((s * t : P.primeCompl) : R) • z) := by
          refine ⟨embedStrand p r k ((s : R) • y_R), ?_, ?_⟩
          · have hw := embedStrand_isWeight p r k ((s : R) • y_R)
            have heq : (r : ℤ) + (k : ℤ) * (p : ℤ) = h - (p : ℤ) := by
              rw [hh_eq]; push_cast; ring
            rwa [heq] at hw
          · rw [← koszulStrandMatrix_mulVec hp.one_le u τ k ((s : R) • y_R), hsy]
            ext q'
            simp only [embedStrand, Pi.smul_apply, smul_eq_mul]
            rw [← hx₀_emb]
            simp only [embedStrand]
            split_ifs <;> simp
        have hst_mem : ((s * t : P.primeCompl) : R) ∈ P := hAnn hbdry_R
        exact (s * t).2 hst_mem
  -- Step 2: Apply `lemma4_local` over `Localization.AtPrime P`.
  have hres : (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).HasNonzeroH k₀ :=
    lemma4_local C_loc k₀ hloc
  -- Step 3: Convert `(C_loc.map residue).HasNonzeroH k₀` back to `HasNonzeroCohom`.
  have hmap_eq : ∀ i,
      (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d i =
        koszulStrandMatrix p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) i := by
    intro i
    have h1 := koszulStrandComplex_map_d ψ hp hp2 r u τ i
    rw [← h1]
    ext q₁ q₂
    rfl
  rcases hres with ⟨v_raw, hv_cyc_raw, hv_nb⟩
  let v : strandIdx m n p r k₀ → IsLocalRing.ResidueField (Localization.AtPrime P) := v_raw
  have hv_cyc : koszulStrandMatrix p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k₀ *ᵥ v = 0 := by
    rw [← hmap_eq k₀]
    exact hv_cyc_raw
  refine ⟨embedStrand p r k₀ v, ?_, ?_⟩
  · refine ⟨hh_eq.symm ▸ embedStrand_isWeight p r k₀ v, ?_⟩
    rw [← koszulStrandMatrix_mulVec hp.one_le _ _ k₀ v, hv_cyc]
    ext q; simp [embedStrand]
  · rintro ⟨y_res, hy_wt, hDy⟩
    apply hv_nb
    cases k₀ with
    | zero =>
      have hneg : h - (p : ℤ) < 0 := by rw [hh_eq]; simp; omega
      have hy0 : y_res = 0 := eq_zero_of_isWeight_neg hp2 hneg hy_wt
      rw [hy0, map_zero] at hDy
      change v = 0
      have h1 := congrArg (projStrand p r 0) hDy.symm
      rw [projStrand_embedStrand] at h1
      exact h1
    | succ k =>
      have hy_wt' : ExtMod.IsWeight p ((r : ℤ) + (k : ℤ) * (p : ℤ)) y_res := by
        have heq : h - (p : ℤ) = (r : ℤ) + (k : ℤ) * (p : ℤ) := by
          rw [hh_eq]; push_cast; ring
        rwa [← heq]
      refine ⟨projStrand p r k y_res, ?_⟩
      change (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d k *ᵥ
        projStrand p r k y_res = v
      rw [hmap_eq k]
      have h1 := koszulStrandMatrix_mulVec hp.one_le
        (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k (projStrand p r k y_res)
      rw [embedStrand_projStrand p r k hy_wt', hDy] at h1
      have h2 := congrArg (projStrand p r (k + 1)) h1
      rw [projStrand_embedStrand, projStrand_embedStrand] at h2
      exact h2

end Lemma4

end AdditiveBases
