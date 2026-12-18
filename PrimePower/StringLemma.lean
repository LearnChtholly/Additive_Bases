module

/-
  PrimePower/StringLemma.lean
  Formalization of Lemma `lem:dpstring` (the Exact Divided-Power String Lemma)
  for ALL primes `p` (including `p = 2`) and ALL `r : ℕ` (`q₀ = p ^ r`):
  - Weight `dpStringWeight p r` and differential `dpStringDiff p r v` on `ExtMod K s 1`
  - Abstract graded divided-power modules `DPMod K p ι`, tensoring `tensY` with `K[y]/(y^2)`,
    and SES cohomology vanishing transfer
  - Standard modules `stdDPMod K hp ℓ b` and explicit `p`-block cohomology vanishing
  - Induction from `A_∅ = stdDPMod K hp 1 0` to `A_s` and rescaling to arbitrary nonzero `v`
  - Main theorem `dp_string_lemma`.
-/
public import PrimePower.DividedPower
public import AdditiveBases.OneDirection

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace AdditiveBases.PrimePower

/-! ### Section 1: Weight grading and differential on `ExtMod K s 1` -/

section ExtDPString

/-- Weight `h = 2|S| + (p - 2) * p^r * |I|` on `ExtMod K s 1`. -/
def dpStringWeight (p r : ℕ) {s : ℕ} (S : Finset (Fin s)) (I : Finset (Fin 1)) : ℤ :=
  2 * (S.card : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) * (I.card : ℤ)

/-- Homogeneity of weight `h` with respect to `dpStringWeight p r`. -/
def IsDPWeight {K : Type*} [CommRing K] (p r : ℕ) {s : ℕ} (h : ℤ) (x : ExtMod K s 1) : Prop :=
  ∀ S I, dpStringWeight p r S I ≠ h → x (S, I) = 0

lemma isDPWeight_add {K : Type*} [CommRing K] {p r s : ℕ} {h : ℤ} {x y : ExtMod K s 1}
    (hx : IsDPWeight p r h x) (hy : IsDPWeight p r h y) :
    IsDPWeight p r h (x + y) := fun S I hne => by
  simp [hx S I hne, hy S I hne]

lemma isDPWeight_mulA {K : Type*} [CommRing K] {p r s e : ℕ} {h : ℤ}
    {a : SqZeroAlg K s} {x : ExtMod K s 1}
    (ha : a.IsHomog e) (hx : IsDPWeight p r h x) :
    IsDPWeight p r (h + 2 * (e : ℤ)) (ExtMod.mulA a x) := by
  intro S I hne
  rw [ExtMod.mulA_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  by_cases hJe : J.card = e
  · have hsub := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hne' : dpStringWeight p r (S \ J) I ≠ h := by
      unfold dpStringWeight at hne ⊢
      omega
    rw [hx (S \ J) I hne', mul_zero]
  · rw [ha J hJe, zero_mul]

lemma isDPWeight_eps0 {K : Type*} [CommRing K] {p r s : ℕ} {h : ℤ} {x : ExtMod K s 1}
    (hx : IsDPWeight p r h x) :
    IsDPWeight p r (h + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ)) (ExtMod.eps 0 x) := by
  intro S I hne
  rw [ExtMod.eps_apply]
  split_ifs with h0
  · have hcard : ((I.erase 0).card : ℤ) + 1 = (I.card : ℤ) := by
      have := Finset.card_erase_add_one h0
      omega
    have hne' : dpStringWeight p r S (I.erase 0) ≠ h := by
      unfold dpStringWeight at hne ⊢
      intro heq
      apply hne
      rw [← hcard, ← heq]
      ring
    rw [hx S (I.erase 0) hne', mul_zero]
  · rfl

lemma isDPWeight_iota0 {K : Type*} [CommRing K] {p r s : ℕ} {h : ℤ} {x : ExtMod K s 1}
    (hx : IsDPWeight p r h x) :
    IsDPWeight p r (h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ)) (ExtMod.iota 0 x) := by
  intro S I hne
  rw [ExtMod.iota_apply]
  by_cases h0 : (0 : Fin 1) ∉ I
  · rw [ite_eq_left h0]
    have hcard : ((insert 0 I).card : ℤ) = (I.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem h0]; push_cast; ring
    have hne' : dpStringWeight p r S (insert 0 I) ≠ h := by
      unfold dpStringWeight at hne ⊢
      intro heq
      apply hne
      rw [hcard] at heq
      rw [← heq]
      ring
    rw [hx S (insert 0 I) hne', mul_zero]
  · rw [ite_eq_right h0]

/-- Divided-power differential `D_{L^{[p^r]}} = u^{[p^r]} ε_0 + (u^{[p^r]})^{p-1} ι_0` on `ExtMod K s 1`. -/
def dpStringDiff {K : Type*} [CommRing K] (p r : ℕ) {s : ℕ} (v : Fin s → K) :
    ExtMod K s 1 →ₗ[K] ExtMod K s 1 :=
  ExtMod.mulALin (divPow v (p ^ r)) ∘ₗ ExtMod.eps 0 +
    ExtMod.mulALin ((divPow v (p ^ r)) ^ (p - 1)) ∘ₗ ExtMod.iota 0

lemma dpStringDiff_apply {K : Type*} [CommRing K] (p r : ℕ) {s : ℕ}
    (v : Fin s → K) (x : ExtMod K s 1) :
    dpStringDiff p r v x =
      ExtMod.mulA (divPow v (p ^ r)) (ExtMod.eps 0 x) +
        ExtMod.mulA ((divPow v (p ^ r)) ^ (p - 1)) (ExtMod.iota 0 x) := rfl

/-- `dpStringDiff p r v` raises `dpStringWeight p r` by `+p^{r+1}`. -/
lemma dpStringDiff_isWeight {K : Type*} [CommRing K] {p r s : ℕ} (hp : 1 ≤ p)
    (v : Fin s → K) {h : ℤ} {x : ExtMod K s 1} (hx : IsDPWeight p r h x) :
    IsDPWeight p r (h + (p ^ (r + 1) : ℤ)) (dpStringDiff p r v x) := by
  rw [dpStringDiff_apply]
  refine isDPWeight_add ?_ ?_
  · have h1 := isDPWeight_mulA (divPow_isHomog v (p ^ r)) (isDPWeight_eps0 hx)
    have heq : h + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) + 2 * ((p ^ r : ℕ) : ℤ) =
        h + (p ^ (r + 1) : ℤ) := by
      rw [pow_succ']
      push_cast
      ring
    rwa [heq] at h1
  · have h2 := isDPWeight_mulA ((divPow_isHomog v (p ^ r)).pow (p - 1)) (isDPWeight_iota0 hx)
    have heq : h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) + 2 * (((p - 1) * p ^ r : ℕ) : ℤ) =
        h + (p ^ (r + 1) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hp, pow_succ']
      push_cast
      ring
    rwa [heq] at h2

/-- `(dpStringDiff p r v)^2 = 0` in characteristic `p` (for all primes `p`, including `p = 2`). -/
lemma dpStringDiff_sq {K : Type*} [CommRing K] {p r s : ℕ} [CharP K p] (hp : p.Prime)
    (v : Fin s → K) (x : ExtMod K s 1) :
    dpStringDiff p r v (dpStringDiff p r v x) = 0 := by
  let a : SqZeroAlg K s := divPow v (p ^ r)
  let b : SqZeroAlg K s := a ^ (p - 1)
  change ExtMod.mulA a (ExtMod.eps 0 (ExtMod.mulA a (ExtMod.eps 0 x) +
        ExtMod.mulA b (ExtMod.iota 0 x))) +
      ExtMod.mulA b (ExtMod.iota 0 (ExtMod.mulA a (ExtMod.eps 0 x) +
        ExtMod.mulA b (ExtMod.iota 0 x))) = 0
  simp only [map_add, ExtMod.eps_mulA, ExtMod.iota_mulA,
    ExtMod.eps_self, ExtMod.iota_self, ExtMod.mulA_zero_right, zero_add, add_zero,
    ← ExtMod.mulA_mul]
  rw [mul_comm b a, ← ExtMod.mulA_add_right, ExtMod.eps_iota_anticomm]
  simp only [ite_true]
  have hab : a * b = 0 := by
    dsimp only [a, b]
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
    exact divPow_pow_char_eq_zero hp v (Nat.one_le_pow r p hp.pos)
  rw [hab, ExtMod.mulA_zero_left]

/-- Cohomology vanishing for `dpStringDiff p r v` in weight `h`. -/
def dpStringVanishes {K : Type*} [CommRing K] (p r : ℕ) {s : ℕ}
    (v : Fin s → K) (h : ℤ) : Prop :=
  ∀ x : ExtMod K s 1, IsDPWeight p r h x → dpStringDiff p r v x = 0 →
    ∃ y : ExtMod K s 1,
      IsDPWeight p r (h - (p ^ (r + 1) : ℤ)) y ∧ dpStringDiff p r v y = x

end ExtDPString

/-! ### Section 2: Graded divided-power modules `DPMod` and SES vanishing -/

section DPModSection

/-- Finite-dimensional graded module with divided-power operators `act d` of degree `+d`. -/
structure DPMod (K : Type*) [CommRing K] (p : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  deg : ι → ℕ
  act : ℕ → (ι → K) →ₗ[K] (ι → K)
  act_zero : act 0 = LinearMap.id
  act_deg : ∀ d (i j : ι), deg j ≠ deg i + d → act d (Pi.single i 1) j = 0
  act_comm : ∀ d₁ d₂, act d₁ ∘ₗ act d₂ = act d₂ ∘ₗ act d₁
  act_prime_pow : ∀ r : ℕ, (act (p ^ r)) ^ p = 0

lemma pi_eq_sum_single {K : Type*} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → K) : x = ∑ i : ι, x i • Pi.single i (1 : K) := by
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma DPMod.act_deg_apply {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) (x : ι → K) (k : ℕ) (hx : ∀ i, M.deg i ≠ k → x i = 0) :
    ∀ j, M.deg j ≠ k + d → M.act d x j = 0 := by
  intro j hj
  conv_lhs => rw [pi_eq_sum_single x, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : M.deg i = k
  · have hne : M.deg j ≠ M.deg i + d := by omega
    rw [M.act_deg d i j hne, mul_zero]
  · rw [hx i hi, zero_mul]

lemma DPMod.act_isWeight {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) {w : ℤ} {x : ι → K}
    (hx : ∀ i, 2 * (M.deg i : ℤ) ≠ w → x i = 0) :
    ∀ j, 2 * (M.deg j : ℤ) ≠ w + 2 * (d : ℤ) → M.act d x j = 0 := by
  by_cases hw : ∃ k : ℕ, w = 2 * (k : ℤ)
  · rcases hw with ⟨k, rfl⟩
    intro j hj
    exact M.act_deg_apply d x k (fun i hi => hx i (by omega)) j (by omega)
  · have hx0 : x = 0 := by
      ext i
      exact hx i (fun heq => hw ⟨M.deg i, heq.symm⟩)
    intro j _
    simp [hx0]

lemma DPMod.act_pow_isWeight {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) : ∀ (m : ℕ) {w : ℤ} {x : ι → K},
    (∀ i, 2 * (M.deg i : ℤ) ≠ w → x i = 0) →
    ∀ j, 2 * (M.deg j : ℤ) ≠ w + 2 * ((m * d : ℕ) : ℤ) → ((M.act d) ^ m) x j = 0
  | 0, w, x, hx, j, hj => by
      simpa using hx j (by simpa using hj)
  | m + 1, w, x, hx, j, hj => by
      rw [pow_succ', mul_apply_eq_comp]
      refine M.act_isWeight d (DPMod.act_pow_isWeight M d m hx) j ?_
      have heq : w + 2 * (((m + 1) * d : ℕ) : ℤ) = w + 2 * ((m * d : ℕ) : ℤ) + 2 * (d : ℤ) := by
        rw [Nat.add_mul, one_mul, Nat.cast_add]
        ring
      rwa [← heq]

/-- Weight predicate on `(ι → K) × (ι → K)` corresponding to `dpStringWeight`. -/
def IsDPModWeight {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (r : ℕ) (h : ℤ) (x : (ι → K) × (ι → K)) : Prop :=
  (∀ i, 2 * (M.deg i : ℤ) ≠ h → x.1 i = 0) ∧
    (∀ i, 2 * (M.deg i : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) ≠ h → x.2 i = 0)

lemma isDPModWeight_add {K : Type*} [CommRing K] {p r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : DPMod K p ι} {h : ℤ} {x y : (ι → K) × (ι → K)}
    (hx : IsDPModWeight M r h x) (hy : IsDPModWeight M r h y) :
    IsDPModWeight M r h (x + y) :=
  ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩

lemma isDPModWeight_sub {K : Type*} [CommRing K] {p r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : DPMod K p ι} {h : ℤ} {x y : (ι → K) × (ι → K)}
    (hx : IsDPModWeight M r h x) (hy : IsDPModWeight M r h y) :
    IsDPModWeight M r h (x - y) :=
  ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩

/-- Weight-`h` projection on `(ι → K) × (ι → K)`. -/
def dpModProj {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (r : ℕ) (h : ℤ) :
    (ι → K) × (ι → K) →ₗ[K] (ι → K) × (ι → K) where
  toFun x :=
    (fun i => if 2 * (M.deg i : ℤ) = h then x.1 i else 0,
     fun i => if 2 * (M.deg i : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) = h then x.2 i else 0)
  map_add' x y := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' c x := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> split_ifs <;> ring

lemma isDPModWeight_dpModProj {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (r : ℕ) (h : ℤ) (x : (ι → K) × (ι → K)) :
    IsDPModWeight M r h (dpModProj M r h x) := by
  constructor
  · intro i hi
    simp only [dpModProj, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1
    · exact absurd h1 hi
    · rfl
  · intro i hi
    simp only [dpModProj, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h2
    · exact absurd h2 hi
    · rfl

lemma dpModProj_eq_self {K : Type*} [CommRing K] {p r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : DPMod K p ι} {h : ℤ} {x : (ι → K) × (ι → K)} (hx : IsDPModWeight M r h x) :
    dpModProj M r h x = x := by
  ext i
  · dsimp [dpModProj]
    split_ifs with h1
    · rfl
    · exact (hx.1 i h1).symm
  · dsimp [dpModProj]
    split_ifs with h2
    · rfl
    · exact (hx.2 i h2).symm

/-- Associated differential `D(a, b) = (L^{p-1} b, L a)` for `L = M.act (p ^ r)`. -/
def dpModDiff {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (r : ℕ) :
    (ι → K) × (ι → K) →ₗ[K] (ι → K) × (ι → K) where
  toFun x := (((M.act (p ^ r)) ^ (p - 1)) x.2, M.act (p ^ r) x.1)
  map_add' x y := by ext <;> simp [map_add]
  map_smul' c x := by ext <;> simp [map_smul]

@[simp] lemma dpModDiff_apply {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (r : ℕ) (x : (ι → K) × (ι → K)) :
    dpModDiff M r x = (((M.act (p ^ r)) ^ (p - 1)) x.2, M.act (p ^ r) x.1) := rfl

lemma dpModDiff_isWeight {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hp : 1 ≤ p) (M : DPMod K p ι) (r : ℕ) {h : ℤ} {x : (ι → K) × (ι → K)}
    (hx : IsDPModWeight M r h x) :
    IsDPModWeight M r (h + (p ^ (r + 1) : ℤ)) (dpModDiff M r x) := by
  constructor
  · intro j hj
    refine DPMod.act_pow_isWeight M (p ^ r) (p - 1) (w := h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ))
      (fun i hi => hx.2 i (by omega)) j ?_
    have heq : h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) + 2 * (((p - 1) * p ^ r : ℕ) : ℤ) =
        h + (p ^ (r + 1) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hp, pow_succ']
      push_cast
      ring
    rwa [heq]
  · intro j hj
    refine M.act_isWeight (p ^ r) hx.1 j ?_
    have heq : h + 2 * ((p ^ r : ℕ) : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) =
        h + (p ^ (r + 1) : ℤ) := by
      rw [pow_succ']
      push_cast
      ring
    intro heq'
    apply hj
    rw [← heq]
    omega

lemma dpModDiff_sq {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hp : p.Prime) (M : DPMod K p ι) (r : ℕ) (x : (ι → K) × (ι → K)) :
    dpModDiff M r (dpModDiff M r x) = 0 := by
  ext i
  · change (((M.act (p ^ r)) ^ (p - 1)) (M.act (p ^ r) x.1)) i = 0
    have hpow : (M.act (p ^ r)) ^ (p - 1) * M.act (p ^ r) = (M.act (p ^ r)) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    rw [← mul_apply_eq_comp, hpow, M.act_prime_pow r]
    rfl
  · change (M.act (p ^ r) (((M.act (p ^ r)) ^ (p - 1)) x.2)) i = 0
    have hpow : M.act (p ^ r) * (M.act (p ^ r)) ^ (p - 1) = (M.act (p ^ r)) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [← mul_apply_eq_comp, hpow, M.act_prime_pow r]
    rfl

/-- Cohomology vanishing for `dpModDiff M r` in weight `h`. -/
def dpModVanishes {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (r : ℕ) (h : ℤ) : Prop :=
  ∀ x : (ι → K) × (ι → K), IsDPModWeight M r h x → dpModDiff M r x = 0 →
    ∃ y : (ι → K) × (ι → K),
      IsDPModWeight M r (h - (p ^ (r + 1) : ℤ)) y ∧ dpModDiff M r y = x

lemma dpModVanishes_of_isEmpty {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : DPMod K p ι) [IsEmpty ι] (r : ℕ) (h : ℤ) :
    dpModVanishes M r h := by
  intro x _ _
  refine ⟨0, ⟨fun i _ => isEmptyElim i, fun i _ => isEmptyElim i⟩, ?_⟩
  ext i <;> exact isEmptyElim i

/-- Morphism of graded divided-power modules. -/
structure DPModHom {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M₁ : DPMod K p ι₁) (M₂ : DPMod K p ι₂) where
  toLinearMap : (ι₁ → K) →ₗ[K] (ι₂ → K)
  map_deg : ∀ (i : ι₁) (j : ι₂), M₂.deg j ≠ M₁.deg i → toLinearMap (Pi.single i 1) j = 0
  map_act : ∀ d, toLinearMap ∘ₗ M₁.act d = M₂.act d ∘ₗ toLinearMap

lemma DPModHom.map_deg_apply {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) (x : ι₁ → K) (k : ℕ) (hx : ∀ i, M₁.deg i ≠ k → x i = 0) :
    ∀ j, M₂.deg j ≠ k → f.toLinearMap x j = 0 := by
  intro j hj
  conv_lhs => rw [pi_eq_sum_single x, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : M₁.deg i = k
  · have hne : M₂.deg j ≠ M₁.deg i := by omega
    rw [f.map_deg i j hne, mul_zero]
  · rw [hx i hi, zero_mul]

lemma DPModHom.map_isWeight {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) {w : ℤ} {x : ι₁ → K}
    (hx : ∀ i, 2 * (M₁.deg i : ℤ) ≠ w → x i = 0) :
    ∀ j, 2 * (M₂.deg j : ℤ) ≠ w → f.toLinearMap x j = 0 := by
  by_cases hw : ∃ k : ℕ, w = 2 * (k : ℤ)
  · rcases hw with ⟨k, rfl⟩
    intro j hj
    exact f.map_deg_apply x k (fun i hi => hx i (by omega)) j (by omega)
  · have hx0 : x = 0 := by
      ext i
      exact hx i (fun heq => hw ⟨M₁.deg i, heq.symm⟩)
    intro j _
    simp [hx0]

lemma DPModHom.map_proj {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) (w : ℤ) (x : ι₁ → K) :
    f.toLinearMap (fun i => if 2 * (M₁.deg i : ℤ) = w then x i else 0) =
      fun j => if 2 * (M₂.deg j : ℤ) = w then f.toLinearMap x j else 0 := by
  let x_eq : ι₁ → K := fun i => if 2 * (M₁.deg i : ℤ) = w then x i else 0
  let x_ne : ι₁ → K := fun i => if 2 * (M₁.deg i : ℤ) ≠ w then x i else 0
  have hsum : x = x_eq + x_ne := by
    ext i
    dsimp [x_eq, x_ne]
    split_ifs <;> simp
  have h_eq : ∀ j, 2 * (M₂.deg j : ℤ) ≠ w → f.toLinearMap x_eq j = 0 :=
    f.map_isWeight (fun i hi => by dsimp [x_eq]; simp [hi])
  have h_ne : ∀ j, 2 * (M₂.deg j : ℤ) = w → f.toLinearMap x_ne j = 0 := by
    intro j hj
    conv_lhs => rw [pi_eq_sum_single x_ne, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : 2 * (M₁.deg i : ℤ) = w
    · dsimp [x_ne]; simp [hi]
    · have hne : M₂.deg j ≠ M₁.deg i := by omega
      rw [f.map_deg i j hne, mul_zero]
  ext j
  by_cases hj : 2 * (M₂.deg j : ℤ) = w
  · rw [ite_eq_left hj]
    conv_rhs => rw [hsum, map_add, Pi.add_apply, h_ne j hj, add_zero]
  · rw [ite_eq_right hj, h_eq j hj]

lemma DPModHom.map_act_pow {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) (d : ℕ) :
    ∀ m : ℕ, f.toLinearMap ∘ₗ ((M₁.act d) ^ m) = ((M₂.act d) ^ m) ∘ₗ f.toLinearMap
  | 0 => LinearMap.ext fun _ => rfl
  | m + 1 => by
      have h1 := f.map_act d
      have hm := f.map_act_pow d m
      refine LinearMap.ext fun x => funext fun j => ?_
      simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
      have h1' := congrFun (congrArg DFunLike.coe h1) (((M₁.act d) ^ m) x)
      have hm' := congrFun (congrArg DFunLike.coe hm) x
      dsimp only [LinearMap.comp_apply] at h1' hm'
      rw [h1', hm']

def DPModHom.mapProd {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} (f : DPModHom M₁ M₂) :
    (ι₁ → K) × (ι₁ → K) →ₗ[K] (ι₂ → K) × (ι₂ → K) :=
  LinearMap.prodMap f.toLinearMap f.toLinearMap

lemma DPModHom.mapProd_isWeight {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) (r : ℕ) (h : ℤ) {x : (ι₁ → K) × (ι₁ → K)}
    (hx : IsDPModWeight M₁ r h x) :
    IsDPModWeight M₂ r h (f.mapProd x) :=
  ⟨f.map_isWeight hx.1,
   fun j hj => f.map_isWeight (w := h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ))
     (fun i hi => hx.2 i (by omega)) j (by omega)⟩

lemma DPModHom.mapProd_proj {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) (r : ℕ) (h : ℤ) (x : (ι₁ → K) × (ι₁ → K)) :
    f.mapProd (dpModProj M₁ r h x) = dpModProj M₂ r h (f.mapProd x) := by
  ext i
  · exact congrFun (f.map_proj h x.1) i
  · have hiff1 : (fun k => if 2 * (M₁.deg k : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) = h
        then x.2 k else 0) =
        fun k => if 2 * (M₁.deg k : ℤ) = h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ)
          then x.2 k else 0 := by
      ext k; simp [eq_sub_iff_add_eq]
    have hiff2 : (if 2 * (M₂.deg i : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) = h
        then f.toLinearMap x.2 i else 0) =
        if 2 * (M₂.deg i : ℤ) = h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ)
          then f.toLinearMap x.2 i else 0 := by
      simp [eq_sub_iff_add_eq]
    change f.toLinearMap (fun k => if 2 * (M₁.deg k : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) = h
        then x.2 k else 0) i =
      if 2 * (M₂.deg i : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) = h
        then f.toLinearMap x.2 i else 0
    rw [hiff1, hiff2]
    exact congrFun (f.map_proj (h - ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ)) x.2) i

lemma DPModHom.mapProd_diff {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (f : DPModHom M₁ M₂) (r : ℕ) (x : (ι₁ → K) × (ι₁ → K)) :
    f.mapProd (dpModDiff M₁ r x) = dpModDiff M₂ r (f.mapProd x) := by
  have h1 := congrArg (fun g => g x.1) (f.map_act (p ^ r))
  have h2 := congrArg (fun g => g x.2) (f.map_act_pow (p ^ r) (p - 1))
  dsimp [LinearMap.comp_apply] at h1 h2
  ext i
  · exact congrFun h2 i
  · exact congrFun h1 i

/-- Isomorphism of `DPMod`s induced by a degree-preserving linear equivalence. -/
structure DPModIso {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M₁ : DPMod K p ι₁) (M₂ : DPMod K p ι₂) where
  toEquiv : (ι₁ → K) ≃ₗ[K] (ι₂ → K)
  map_deg : ∀ (i : ι₁) (j : ι₂), M₂.deg j ≠ M₁.deg i → toEquiv (Pi.single i 1) j = 0
  symm_deg : ∀ (j : ι₂) (i : ι₁), M₁.deg i ≠ M₂.deg j → toEquiv.symm (Pi.single j 1) i = 0
  map_act : ∀ d, (toEquiv : (ι₁ → K) →ₗ[K] (ι₂ → K)) ∘ₗ M₁.act d =
    M₂.act d ∘ₗ (toEquiv : (ι₁ → K) →ₗ[K] (ι₂ → K))

def DPModIso.toHom {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} (e : DPModIso M₁ M₂) : DPModHom M₁ M₂ where
  toLinearMap := e.toEquiv
  map_deg := e.map_deg
  map_act := e.map_act

def DPModIso.symmHom {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} (e : DPModIso M₁ M₂) : DPModHom M₂ M₁ where
  toLinearMap := e.toEquiv.symm
  map_deg := e.symm_deg
  map_act d := LinearMap.ext fun x => by
    apply e.toEquiv.injective
    have h1 := congrArg (fun g => g (e.toEquiv.symm x)) (e.map_act d)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    exact h1.symm

def DPModIso.refl {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) : DPModIso M M where
  toEquiv := LinearEquiv.refl K (ι → K)
  map_deg i j hij := by
    simp only [LinearEquiv.refl_apply, Pi.single_apply]
    split_ifs with h
    · subst h; exact absurd rfl hij
    · rfl
  symm_deg j i hji := by
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, Pi.single_apply]
    split_ifs with h
    · subst h; exact absurd rfl hji
    · rfl
  map_act _ := rfl

def DPModIso.trans {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ ι₃ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} {M₃ : DPMod K p ι₃}
    (e₁ : DPModIso M₁ M₂) (e₂ : DPModIso M₂ M₃) : DPModIso M₁ M₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_deg i k hik := by
    change e₂.toEquiv (e₁.toEquiv (Pi.single i 1)) k = 0
    refine e₂.toHom.map_deg_apply _ (M₁.deg i) ?_ k hik
    intro j hj
    exact e₁.map_deg i j hj
  symm_deg k i hki := by
    change e₁.toEquiv.symm (e₂.toEquiv.symm (Pi.single k 1)) i = 0
    refine e₁.symmHom.map_deg_apply _ (M₃.deg k) ?_ i hki
    intro j hj
    exact e₂.symm_deg k j hj
  map_act d := LinearMap.ext fun x => by
    have h1 := congrArg (fun g => g x) (e₁.map_act d)
    have h2 := congrArg (fun g => g (e₁.toEquiv x)) (e₂.map_act d)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h1 h2 ⊢
    rw [h1, h2]

/-- Construct a `DPModIso` from an index bijection preserving `deg` and commuting with `act`. -/
def DPModIso.ofEquiv {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (σ : ι₁ ≃ ι₂) (hdeg : ∀ i, M₂.deg (σ i) = M₁.deg i)
    (hact : ∀ d (x : ι₁ → K) (j : ι₂), M₂.act d (x ∘ σ.symm) j = M₁.act d x (σ.symm j)) :
    DPModIso M₁ M₂ where
  toEquiv :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun y => y ∘ σ
      left_inv := fun x => by ext i; simp
      right_inv := fun y => by ext j; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_deg i j hij := by
    change (Pi.single i (1 : K) : ι₁ → K) (σ.symm j) = 0
    rw [Pi.single_apply]
    split_ifs with h
    · exfalso; apply hij; rw [← hdeg i, ← h, σ.apply_symm_apply]
    · rfl
  symm_deg j i hji := by
    change (Pi.single j (1 : K) : ι₂ → K) (σ i) = 0
    rw [Pi.single_apply]
    split_ifs with h
    · exfalso; apply hji; rw [← h, hdeg]
    · rfl
  map_act d := LinearMap.ext fun x => funext fun j => (hact d x j).symm

lemma dpModVanishes_of_iso {K : Type*} [CommRing K] {p r : ℕ} {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂}
    (e : DPModIso M₁ M₂) {h : ℤ} (hvan : dpModVanishes M₂ r h) :
    dpModVanishes M₁ r h := by
  intro x hx_wt hx_cyc
  have hcyc : dpModDiff M₂ r (e.toHom.mapProd x) = 0 := by
    rw [← e.toHom.mapProd_diff r x, hx_cyc, map_zero]
  obtain ⟨y₂, hy₂_wt, hy₂_eq⟩ := hvan (e.toHom.mapProd x) (e.toHom.mapProd_isWeight r h hx_wt) hcyc
  refine ⟨e.symmHom.mapProd y₂, e.symmHom.mapProd_isWeight r _ hy₂_wt, ?_⟩
  have hinv : e.toHom.mapProd (e.symmHom.mapProd y₂) = y₂ := by
    ext i <;> simp [DPModHom.mapProd, DPModIso.toHom, DPModIso.symmHom]
  have heq : e.toHom.mapProd (dpModDiff M₁ r (e.symmHom.mapProd y₂)) = e.toHom.mapProd x := by
    rw [e.toHom.mapProd_diff, hinv, hy₂_eq]
  ext i
  · exact congrFun (e.toEquiv.injective (congrArg Prod.fst heq)) i
  · exact congrFun (e.toEquiv.injective (congrArg Prod.snd heq)) i

/-- Short exact sequence `0 → M₁ → M₂ → M₃ → 0` of graded divided-power modules. -/
structure DPModSES {K : Type*} [CommRing K] {p : ℕ} {ι₁ ι₂ ι₃ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M₁ : DPMod K p ι₁) (M₂ : DPMod K p ι₂) (M₃ : DPMod K p ι₃) where
  inj : DPModHom M₁ M₂
  surj : DPModHom M₂ M₃
  hinj : Function.Injective inj.toLinearMap
  hsurj : Function.Surjective surj.toLinearMap
  exact : ∀ x, surj.toLinearMap x = 0 ↔ ∃ y, inj.toLinearMap y = x

/-- SES cohomology vanishing transfer: if `M₁` and `M₃` vanish in weight `h`, so does `M₂`. -/
lemma dpMod_ses_vanishes {K : Type*} [CommRing K] {p r : ℕ} (hp : p.Prime)
    {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} {M₃ : DPMod K p ι₃}
    (S : DPModSES M₁ M₂ M₃) (h : ℤ)
    (h1 : dpModVanishes M₁ r h) (h3 : dpModVanishes M₃ r h) :
    dpModVanishes M₂ r h := by
  intro x₂ hx₂_wt hx₂_cyc
  have hx₃_cyc : dpModDiff M₃ r (S.surj.mapProd x₂) = 0 := by
    rw [← S.surj.mapProd_diff r x₂, hx₂_cyc, map_zero]
  obtain ⟨y₃, hy₃_wt, hy₃_eq⟩ := h3 (S.surj.mapProd x₂) (S.surj.mapProd_isWeight r h hx₂_wt) hx₃_cyc
  obtain ⟨y₂₀_1, hy₂₀_1⟩ := S.hsurj y₃.1
  obtain ⟨y₂₀_2, hy₂₀_2⟩ := S.hsurj y₃.2
  let y₂₀ : (ι₂ → K) × (ι₂ → K) := (y₂₀_1, y₂₀_2)
  have hy₂₀_eq : S.surj.mapProd y₂₀ = y₃ := by
    ext i <;> [exact congrFun hy₂₀_1 i; exact congrFun hy₂₀_2 i]
  let y₂' := dpModProj M₂ r (h - (p ^ (r + 1) : ℤ)) y₂₀
  have hy₂'_wt : IsDPModWeight M₂ r (h - (p ^ (r + 1) : ℤ)) y₂' :=
    isDPModWeight_dpModProj M₂ r (h - (p ^ (r + 1) : ℤ)) y₂₀
  have hy₂'_surj : S.surj.mapProd y₂' = y₃ := by
    dsimp only [y₂']
    rw [S.surj.mapProd_proj, hy₂₀_eq, dpModProj_eq_self hy₃_wt]
  let z₂ := x₂ - dpModDiff M₂ r y₂'
  have hz₂_wt : IsDPModWeight M₂ r h z₂ := by
    refine isDPModWeight_sub hx₂_wt ?_
    have hdiff := dpModDiff_isWeight hp.one_le M₂ r hy₂'_wt
    have heq : h - (p ^ (r + 1) : ℤ) + (p ^ (r + 1) : ℤ) = h := by ring
    rwa [heq] at hdiff
  have hz₂_surj : S.surj.mapProd z₂ = 0 := by
    dsimp only [z₂]
    rw [map_sub, S.surj.mapProd_diff, hy₂'_surj, hy₃_eq, sub_self]
  obtain ⟨z₁_1, hz₁_1⟩ := (S.exact z₂.1).mp (congrArg Prod.fst hz₂_surj)
  obtain ⟨z₁_2, hz₁_2⟩ := (S.exact z₂.2).mp (congrArg Prod.snd hz₂_surj)
  let z₁ : (ι₁ → K) × (ι₁ → K) := (z₁_1, z₁_2)
  have hz₁_inj : S.inj.mapProd z₁ = z₂ := by
    ext i <;> [exact congrFun hz₁_1 i; exact congrFun hz₁_2 i]
  have hinj_prod : Function.Injective S.inj.mapProd := by
    intro a b hab
    ext i
    · exact congrFun (S.hinj (congrArg Prod.fst hab)) i
    · exact congrFun (S.hinj (congrArg Prod.snd hab)) i
  have hz₁_wt : IsDPModWeight M₁ r h z₁ := by
    have hproj : dpModProj M₁ r h z₁ = z₁ := by
      apply hinj_prod
      rw [S.inj.mapProd_proj, hz₁_inj, dpModProj_eq_self hz₂_wt]
    rw [← hproj]
    exact isDPModWeight_dpModProj M₁ r h z₁
  have hz₁_cyc : dpModDiff M₁ r z₁ = 0 := by
    apply hinj_prod
    rw [map_zero, S.inj.mapProd_diff, hz₁_inj]
    dsimp only [z₂]
    rw [map_sub, hx₂_cyc, dpModDiff_sq hp M₂ r y₂', sub_zero]
  obtain ⟨y₁, hy₁_wt, hy₁_eq⟩ := h1 z₁ hz₁_wt hz₁_cyc
  refine ⟨y₂' + S.inj.mapProd y₁, isDPModWeight_add hy₂'_wt (S.inj.mapProd_isWeight r _ hy₁_wt), ?_⟩
  rw [map_add, ← S.inj.mapProd_diff, hy₁_eq, hz₁_inj]
  dsimp only [z₂]
  abel

end DPModSection

/-! ### Section 3: Tensoring with `K[y]/(y^2)` (`tensY`) -/

section TensYSection

/-- Linear map `act d` on `(ι ⊕ ι) → K` induced by `M ⊗ K[y]/(y^2)`. -/
def tensYAct {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) : ((ι ⊕ ι) → K) →ₗ[K] ((ι ⊕ ι) → K) where
  toFun x := Sum.elim (M.act d (x ∘ Sum.inl))
    (M.act d (x ∘ Sum.inr) + if d = 0 then 0 else M.act (d - 1) (x ∘ Sum.inl))
  map_add' x y := by
    ext ab
    rcases ab with i | i
    · simp only [Sum.elim_inl, Pi.add_apply]
      rw [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, map_add, Pi.add_apply]
    · simp only [Sum.elim_inr, Pi.add_apply]
      rw [show (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl,
          show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, map_add]
      split_ifs <;> simp [map_add, add_add_add_comm]
  map_smul' c x := by
    ext ab
    rcases ab with i | i
    · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl, map_smul, Pi.smul_apply,
        smul_eq_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) from rfl,
          show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl, map_smul]
      split_ifs <;> simp [map_smul, mul_add]

lemma tensYAct_inl {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) (x : (ι ⊕ ι) → K) (i : ι) :
    tensYAct M d x (Sum.inl i) = M.act d (x ∘ Sum.inl) i := rfl

lemma tensYAct_inr {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) (x : (ι ⊕ ι) → K) (i : ι) :
    tensYAct M d x (Sum.inr i) =
      M.act d (x ∘ Sum.inr) i + if d = 0 then 0 else M.act (d - 1) (x ∘ Sum.inl) i := by
  dsimp [tensYAct]
  split_ifs <;> rfl

lemma tensYAct_comp_inl {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) (x : (ι ⊕ ι) → K) :
    tensYAct M d x ∘ Sum.inl = M.act d (x ∘ Sum.inl) := rfl

lemma tensYAct_comp_inr {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) (d : ℕ) (x : (ι ⊕ ι) → K) :
    tensYAct M d x ∘ Sum.inr =
      M.act d (x ∘ Sum.inr) + if d = 0 then 0 else M.act (d - 1) (x ∘ Sum.inl) := by
  ext i
  dsimp only [Function.comp_def]
  rw [tensYAct_inr]
  dsimp only [Pi.add_apply]
  split_ifs <;> rfl

lemma tensYAct_pow {K : Type*} [CommRing K] {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : DPMod K p ι) {d : ℕ} (hd : d ≠ 0) :
    ∀ (k : ℕ) (x : (ι ⊕ ι) → K), 1 ≤ k →
      ((tensYAct M d) ^ k) x =
        Sum.elim (((M.act d) ^ k) (x ∘ Sum.inl))
          (((M.act d) ^ k) (x ∘ Sum.inr) +
            (k : K) • M.act (d - 1) (((M.act d) ^ (k - 1)) (x ∘ Sum.inl)))
  | 0, _, hk => by omega
  | 1, x, _ => by
      ext ab
      rcases ab with i | i
      · simp [tensYAct_inl]
      · simp [tensYAct_inr, hd]
  | k + 2, x, _ => by
      have ih := tensYAct_pow M hd (k + 1) x (Nat.succ_pos k)
      rw [pow_succ', mul_apply_eq_comp, ih]
      have hcomm : M.act d ∘ₗ M.act (d - 1) = M.act (d - 1) ∘ₗ M.act d := M.act_comm d (d - 1)
      have hcomm_apply : ∀ z, M.act d (M.act (d - 1) z) = M.act (d - 1) (M.act d z) :=
        fun z => congrArg (fun g => g z) hcomm
      ext ab
      rcases ab with i | i
      · simp only [tensYAct_inl, Sum.elim_comp_inl, Sum.elim_inl]
        rw [← mul_apply_eq_comp, ← pow_succ']
      · simp only [tensYAct_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
          ite_eq_right hd, Pi.add_apply, map_add, map_smul, Pi.smul_apply, smul_eq_mul]
        have hsub1 : k + 1 - 1 = k := by omega
        have hsub2 : k + 2 - 1 = k + 1 := by omega
        rw [hsub1, hsub2, ← mul_apply_eq_comp (M.act d) ((M.act d) ^ (k + 1)), ← pow_succ',
            hcomm_apply, ← mul_apply_eq_comp (M.act d) ((M.act d) ^ k), ← pow_succ']
        push_cast
        ring

/-- Tensor product `M ⊗ K[y]/(y^2)` as a `DPMod K p (ι ⊕ ι)`. -/
def tensY (K : Type*) [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : DPMod K p ι) : DPMod K p (ι ⊕ ι) where
  deg := Sum.elim M.deg (fun i => M.deg i + 1)
  act := tensYAct M
  act_zero := LinearMap.ext fun x => funext fun ab => by
    rcases ab with i | i
    · simp [tensYAct_inl, M.act_zero]
    · simp [tensYAct_inr, M.act_zero]
  act_deg d a b hne := by
    rcases a with i | i <;> rcases b with j | j
    · simp only [tensYAct_inl]
      have hcomp : (Pi.single (Sum.inl i : ι ⊕ ι) (1 : K)) ∘ Sum.inl = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      rw [hcomp]
      exact M.act_deg d i j hne
    · simp only [tensYAct_inr]
      have hcomp1 : (Pi.single (Sum.inl i : ι ⊕ ι) (1 : K)) ∘ Sum.inr = 0 := by
        ext k; simp
      have hcomp0 : (Pi.single (Sum.inl i : ι ⊕ ι) (1 : K)) ∘ Sum.inl = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      rw [hcomp1, map_zero, Pi.zero_apply, zero_add]
      split_ifs with hd
      · rfl
      · rw [hcomp0]
        exact M.act_deg (d - 1) i j (by dsimp at hne; omega)
    · simp only [tensYAct_inl]
      have hcomp : (Pi.single (Sum.inr i : ι ⊕ ι) (1 : K)) ∘ Sum.inl = 0 := by
        ext k; simp
      rw [hcomp, map_zero, Pi.zero_apply]
    · simp only [tensYAct_inr]
      have hcomp1 : (Pi.single (Sum.inr i : ι ⊕ ι) (1 : K)) ∘ Sum.inr = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have hcomp0 : (Pi.single (Sum.inr i : ι ⊕ ι) (1 : K)) ∘ Sum.inl = 0 := by
        ext k; simp
      rw [hcomp1, hcomp0, map_zero, Pi.zero_apply]
      split_ifs <;> simp [M.act_deg d i j (by dsimp at hne; omega)]
  act_comm d₁ d₂ := LinearMap.ext fun x => funext fun ab => by
    rcases ab with i | i
    · simp only [LinearMap.comp_apply, tensYAct_inl, tensYAct_comp_inl]
      exact congrFun (congrArg (fun g => g (x ∘ Sum.inl)) (M.act_comm d₁ d₂)) i
    · simp only [LinearMap.comp_apply, tensYAct_inr, tensYAct_comp_inl, tensYAct_comp_inr]
      have hc1 := congrFun (congrArg (fun g => g (x ∘ Sum.inr)) (M.act_comm d₁ d₂)) i
      dsimp only [LinearMap.comp_apply] at hc1
      by_cases h1 : d₁ = 0 <;> by_cases h2 : d₂ = 0
      · subst h1 h2; simp [M.act_zero]
      · subst h1; simp [M.act_zero, h2]
      · subst h2; simp [M.act_zero, h1]
      · simp only [h1, h2, ite_false, map_add, Pi.add_apply]
        have hc2 := congrFun (congrArg (fun g => g (x ∘ Sum.inl)) (M.act_comm d₁ (d₂ - 1))) i
        have hc3 := congrFun (congrArg (fun g => g (x ∘ Sum.inl)) (M.act_comm d₂ (d₁ - 1))) i
        dsimp only [LinearMap.comp_apply] at hc2 hc3
        rw [hc1, hc2, ← hc3]
        ring
  act_prime_pow r := by
    have hne : p ^ r ≠ 0 := (pow_pos hp.pos r).ne'
    refine LinearMap.ext fun x => funext fun ab => ?_
    rcases ab with i | i
    · simp only [tensYAct_pow M hne p x hp.one_le, LinearMap.zero_apply, Pi.zero_apply,
        Sum.elim_inl]
      rw [M.act_prime_pow r]
      rfl
    · simp only [tensYAct_pow M hne p x hp.one_le, LinearMap.zero_apply, Pi.zero_apply,
        Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, CharP.cast_eq_zero, zero_mul,
        add_zero]
      rw [M.act_prime_pow r]
      rfl

/-- Functoriality of `tensY` on `DPModHom`. -/
def tensYHom {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} (f : DPModHom M₁ M₂) :
    DPModHom (tensY K hp M₁) (tensY K hp M₂) where
  toLinearMap :=
    { toFun := fun x => Sum.elim (f.toLinearMap (x ∘ Sum.inl)) (f.toLinearMap (x ∘ Sum.inr))
      map_add' := fun x y => by
        ext ab
        rcases ab with i | i
        · simp only [Sum.elim_inl, Pi.add_apply]
          rw [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, map_add, Pi.add_apply]
        · simp only [Sum.elim_inr, Pi.add_apply]
          rw [show (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl, map_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext ab
        rcases ab with i | i
        · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl, map_smul, Pi.smul_apply,
            smul_eq_mul]
        · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [show (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) from rfl, map_smul, Pi.smul_apply,
            smul_eq_mul] }
  map_deg a b hne := by
    rcases a with i | i <;> rcases b with j | j
    · change f.toLinearMap ((Pi.single (Sum.inl i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inl) j = 0
      have hcomp : (Pi.single (Sum.inl i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inl = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      rw [hcomp]
      exact f.map_deg i j hne
    · change f.toLinearMap ((Pi.single (Sum.inl i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inr) j = 0
      have hcomp : (Pi.single (Sum.inl i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inr = 0 := by
        ext k; simp
      rw [hcomp, map_zero, Pi.zero_apply]
    · change f.toLinearMap ((Pi.single (Sum.inr i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inl) j = 0
      have hcomp : (Pi.single (Sum.inr i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inl = 0 := by
        ext k; simp
      rw [hcomp, map_zero, Pi.zero_apply]
    · change f.toLinearMap ((Pi.single (Sum.inr i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inr) j = 0
      have hcomp : (Pi.single (Sum.inr i : ι₁ ⊕ ι₁) (1 : K)) ∘ Sum.inr = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      rw [hcomp]
      dsimp [tensY] at hne
      exact f.map_deg i j (by omega)
  map_act d := LinearMap.ext fun x => funext fun ab => by
    rcases ab with j | j
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
      change f.toLinearMap (M₁.act d (x ∘ Sum.inl)) j =
        M₂.act d (f.toLinearMap (x ∘ Sum.inl)) j
      exact congrFun (congrArg (fun g => g (x ∘ Sum.inl)) (f.map_act d)) j
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
      change f.toLinearMap ((tensYAct M₁ d x) ∘ Sum.inr) j =
        tensYAct M₂ d (Sum.elim (f.toLinearMap (x ∘ Sum.inl)) (f.toLinearMap (x ∘ Sum.inr)))
          (Sum.inr j)
      rw [tensYAct_comp_inr, tensYAct_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, map_add,
        Pi.add_apply]
      congr 1
      · exact congrFun (congrArg (fun g => g (x ∘ Sum.inr)) (f.map_act d)) j
      · split_ifs
        · simp
        · exact congrFun (congrArg (fun g => g (x ∘ Sum.inl)) (f.map_act (d - 1))) j

/-- Functoriality of `tensY` on `DPModIso`. -/
def tensYIso {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} (e : DPModIso M₁ M₂) :
    DPModIso (tensY K hp M₁) (tensY K hp M₂) where
  toEquiv :=
    { toFun := (tensYHom hp e.toHom).toLinearMap
      invFun := (tensYHom hp e.symmHom).toLinearMap
      left_inv := fun x => by
        ext ab
        rcases ab with i | i
        · change e.toEquiv.symm (e.toEquiv (x ∘ Sum.inl)) i = x (Sum.inl i); simp
        · change e.toEquiv.symm (e.toEquiv (x ∘ Sum.inr)) i = x (Sum.inr i); simp
      right_inv := fun y => by
        ext ab
        rcases ab with j | j
        · change e.toEquiv (e.toEquiv.symm (y ∘ Sum.inl)) j = y (Sum.inl j); simp
        · change e.toEquiv (e.toEquiv.symm (y ∘ Sum.inr)) j = y (Sum.inr j); simp
      map_add' := (tensYHom hp e.toHom).toLinearMap.map_add'
      map_smul' := (tensYHom hp e.toHom).toLinearMap.map_smul' }
  map_deg := (tensYHom hp e.toHom).map_deg
  symm_deg := (tensYHom hp e.symmHom).map_deg
  map_act := (tensYHom hp e.toHom).map_act

/-- `tensY` preserves short exact sequences. -/
def tensYSES {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} {M₃ : DPMod K p ι₃}
    (S : DPModSES M₁ M₂ M₃) :
    DPModSES (tensY K hp M₁) (tensY K hp M₂) (tensY K hp M₃) where
  inj := tensYHom hp S.inj
  surj := tensYHom hp S.surj
  hinj a b hab := by
    ext ab
    rcases ab with i | i
    · exact congrFun (S.hinj (by ext k; exact congrFun hab (Sum.inl k))) i
    · exact congrFun (S.hinj (by ext k; exact congrFun hab (Sum.inr k))) i
  hsurj c := by
    obtain ⟨a₀, ha₀⟩ := S.hsurj (c ∘ Sum.inl)
    obtain ⟨a₁, ha₁⟩ := S.hsurj (c ∘ Sum.inr)
    refine ⟨Sum.elim a₀ a₁, ?_⟩
    ext ab
    rcases ab with j | j
    · exact congrFun ha₀ j
    · exact congrFun ha₁ j
  exact x := by
    constructor
    · intro hx
      have h0 : S.surj.toLinearMap (x ∘ Sum.inl) = 0 := by ext j; exact congrFun hx (Sum.inl j)
      have h1 : S.surj.toLinearMap (x ∘ Sum.inr) = 0 := by ext j; exact congrFun hx (Sum.inr j)
      obtain ⟨y₀, hy₀⟩ := (S.exact (x ∘ Sum.inl)).mp h0
      obtain ⟨y₁, hy₁⟩ := (S.exact (x ∘ Sum.inr)).mp h1
      refine ⟨Sum.elim y₀ y₁, ?_⟩
      ext ab
      rcases ab with j | j
      · exact congrFun hy₀ j
      · exact congrFun hy₁ j
    · rintro ⟨y, rfl⟩
      ext ab
      rcases ab with j | j
      · exact congrFun ((S.exact _).mpr ⟨y ∘ Sum.inl, rfl⟩) j
      · exact congrFun ((S.exact _).mpr ⟨y ∘ Sum.inr, rfl⟩) j

/-- Index type for `k`-fold inner tensoring with `K[y]/(y^2)`. -/
def tensYType : ℕ → Type → Type
  | 0, ι => ι
  | k + 1, ι => tensYType k (ι ⊕ ι)

instance instFintypeTensYType : ∀ (k : ℕ) (ι : Type) [Fintype ι], Fintype (tensYType k ι)
  | 0, _, h => h
  | k + 1, ι, _ => instFintypeTensYType k (ι ⊕ ι)

instance instDecidableEqTensYType : ∀ (k : ℕ) (ι : Type) [DecidableEq ι], DecidableEq (tensYType k ι)
  | 0, _, h => h
  | k + 1, ι, _ => instDecidableEqTensYType k (ι ⊕ ι)

lemma tensYType_isEmpty : ∀ (k : ℕ) (ι : Type), IsEmpty ι → IsEmpty (tensYType k ι)
  | 0, _, h => h
  | k + 1, ι, h => tensYType_isEmpty k (ι ⊕ ι) (@instIsEmptySum _ _ h h)

/-- `k`-fold inner tensoring with `K[y]/(y^2)`. -/
def tensYIter (K : Type*) [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι], DPMod K p ι → DPMod K p (tensYType k ι)
  | 0, _, _, _, M => M
  | k + 1, _, _, _, M => tensYIter K hp k (tensY K hp M)

def tensYIterSES {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) :
    ∀ (k : ℕ) {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      [Fintype ι₃] [DecidableEq ι₃]
      {M₁ : DPMod K p ι₁} {M₂ : DPMod K p ι₂} {M₃ : DPMod K p ι₃},
      DPModSES M₁ M₂ M₃ →
      DPModSES (tensYIter K hp k M₁) (tensYIter K hp k M₂) (tensYIter K hp k M₃)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, S => S
  | k + 1, _, _, _, _, _, _, _, _, _, _, _, _, S => tensYIterSES hp k (tensYSES hp S)

def tensY_tensYIter_iso {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (M : DPMod K p ι),
      DPModIso (tensY K hp (tensYIter K hp k M)) (tensYIter K hp (k + 1) M)
  | 0, _, _, _, M => DPModIso.refl (tensY K hp M)
  | k + 1, _, _, _, M => tensY_tensYIter_iso hp k (tensY K hp M)

end TensYSection

/-! ### Section 4: Standard modules `stdDPMod` and `p`-block cohomology vanishing -/

section StdDPModSection

lemma nat_choose_mul_choose_symm (j d₁ d₂ : ℕ) :
    j.choose d₁ * (j - d₁).choose d₂ = j.choose d₂ * (j - d₂).choose d₁ := by
  by_cases h1 : d₁ ≤ j
  · by_cases h2 : d₂ ≤ j - d₁
    · have hle : d₁ + d₂ ≤ j := by omega
      have hL := Nat.choose_mul (n := j) (k := d₁ + d₂) (s := d₁) (Nat.le_add_right d₁ d₂)
      have hR := Nat.choose_mul (n := j) (k := d₂ + d₁) (s := d₂) (Nat.le_add_right d₂ d₁)
      rw [Nat.add_sub_cancel_left] at hL hR
      rw [Nat.choose_symm_add] at hL
      rw [Nat.add_comm d₂ d₁] at hR
      rw [← hL, hR]
    · rw [Nat.choose_eq_zero_of_lt (by omega : j - d₁ < d₂), mul_zero]
      by_cases h3 : d₂ ≤ j
      · rw [Nat.choose_eq_zero_of_lt (by omega : j - d₂ < d₁), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : j < d₂), zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < d₁), zero_mul]
    by_cases h2 : d₂ ≤ j
    · rw [Nat.choose_eq_zero_of_lt (by omega : j - d₂ < d₁), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : j < d₂), zero_mul]

/-- Linear map `act d` on `Fin ℓ → K` mapping `e_i ↦ C(i + d, d) e_{i + d}`. -/
def stdAct {K : Type*} [CommRing K] (ℓ d : ℕ) : (Fin ℓ → K) →ₗ[K] (Fin ℓ → K) where
  toFun x j := if h : d ≤ j.1 then ((j.1.choose d : ℕ) : K) * x ⟨j.1 - d, by omega⟩ else 0
  map_add' x y := by
    ext j
    by_cases h : d ≤ j.1 <;> simp [h, mul_add]
  map_smul' r x := by
    ext j
    by_cases h : d ≤ j.1 <;> simp [h, mul_left_comm]

lemma stdAct_apply {K : Type*} [CommRing K] {ℓ d : ℕ} (x : Fin ℓ → K) (j : Fin ℓ) :
    stdAct ℓ d x j = if h : d ≤ j.1 then ((j.1.choose d : ℕ) : K) * x ⟨j.1 - d, by omega⟩ else 0 :=
  rfl

lemma stdAct_pow_prime_pow_single {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (ℓ r : ℕ) (i : Fin ℓ) :
    ∀ k : ℕ, ((stdAct ℓ (p ^ r)) ^ k) (Pi.single i (1 : K)) =
      if h : i.1 + k * p ^ r < ℓ then
        (∏ t ∈ Finset.range k, ((i.1 / p ^ r + t + 1 : ℕ) : K)) •
          Pi.single ⟨i.1 + k * p ^ r, h⟩ (1 : K)
      else 0
  | 0 => by
      simp [i.isLt]
  | k + 1 => by
      rw [pow_succ', mul_apply_eq_comp, stdAct_pow_prime_pow_single hp ℓ r i k]
      by_cases hk : i.1 + k * p ^ r < ℓ
      · rw [dite_eq_left hk, map_smul]
        ext j
        rw [Pi.smul_apply, smul_eq_mul, stdAct_apply]
        by_cases hk1 : i.1 + (k + 1) * p ^ r < ℓ
        · rw [dite_eq_left hk1, Pi.smul_apply, smul_eq_mul]
          by_cases hj : j.1 = i.1 + (k + 1) * p ^ r
          · have hle : p ^ r ≤ j.1 := by rw [hj, Nat.add_mul, one_mul]; omega
            rw [dite_eq_left hle]
            have hsub : (⟨j.1 - p ^ r, by omega⟩ : Fin ℓ) = ⟨i.1 + k * p ^ r, hk⟩ := by
              ext; dsimp only; rw [hj, Nat.add_mul, one_mul]; omega
            have hj_fin : j = ⟨i.1 + (k + 1) * p ^ r, hk1⟩ := Fin.ext hj
            have hs1 : (Pi.single ⟨i.1 + k * p ^ r, hk⟩ (1 : K) : Fin ℓ → K)
                ⟨j.1 - p ^ r, by omega⟩ = 1 := by
              rw [Pi.single_apply, ite_eq_left hsub]
            have hs2 : (Pi.single ⟨i.1 + (k + 1) * p ^ r, hk1⟩ (1 : K) : Fin ℓ → K) j = 1 := by
              rw [Pi.single_apply, ite_eq_left hj_fin]
            rw [hs1, hs2, mul_one, mul_one]
            have hch : ((j.1.choose (p ^ r) : ℕ) : K) = ((i.1 / p ^ r + k + 1 : ℕ) : K) := by
              have hjeq : j.1 = (i.1 + k * p ^ r) + p ^ r := by
                rw [hj, Nat.add_mul, one_mul, add_assoc]
              rw [hjeq, choose_add_prime_pow_cast hp (i.1 + k * p ^ r) r]
              have hdiv : (i.1 + k * p ^ r) / p ^ r = i.1 / p ^ r + k :=
                Nat.add_mul_div_right i.1 k (pow_pos hp.pos r)
              rw [hdiv, add_assoc]
            rw [hch, Finset.prod_range_succ, mul_comm]
          · have hj_fin : j ≠ ⟨i.1 + (k + 1) * p ^ r, hk1⟩ := fun h => hj (congrArg Fin.val h)
            simp only [Pi.single_apply, ite_eq_right hj_fin, mul_zero]
            by_cases hle : p ^ r ≤ j.1
            · rw [dite_eq_left hle]
              have hne : (⟨j.1 - p ^ r, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + k * p ^ r, hk⟩ := by
                intro heq; apply hj
                have heq' := congrArg Fin.val heq
                dsimp only at heq'
                rw [Nat.add_mul, one_mul]
                omega
              rw [ite_eq_right hne, mul_zero, mul_zero]
            · rw [dite_eq_right hle, mul_zero]
        · rw [dite_eq_right hk1, Pi.zero_apply]
          by_cases hle : p ^ r ≤ j.1
          · rw [dite_eq_left hle]
            have hne : (⟨j.1 - p ^ r, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + k * p ^ r, hk⟩ := by
              intro heq
              apply hk1
              have heq' := congrArg Fin.val heq
              dsimp only at heq'
              rw [Nat.add_mul, one_mul]
              omega
            rw [Pi.single_apply, ite_eq_right hne, mul_zero, mul_zero]
          · rw [dite_eq_right hle, mul_zero]
      · have hk1 : ¬ i.1 + (k + 1) * p ^ r < ℓ := by
          intro hlt; apply hk; rw [Nat.add_mul, one_mul] at hlt; omega
        rw [dite_eq_right hk, dite_eq_right hk1, map_zero]

/-- The standard graded divided-power module `M_ℓ(b)` over `K`. -/
def stdDPMod (K : Type*) [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (ℓ b : ℕ) : DPMod K p (Fin ℓ) where
  deg i := b + i.1
  act := stdAct ℓ
  act_zero := LinearMap.ext fun x => funext fun j => by
    simp [stdAct_apply]
  act_deg d i j hne := by
    rw [stdAct_apply]
    split_ifs with hd
    · have hne' : j.1 - d ≠ i.1 := by dsimp at hne; omega
      simp [Fin.ext_iff, hne']
    · rfl
  act_comm d₁ d₂ := LinearMap.ext fun x => funext fun j => by
    simp only [LinearMap.comp_apply, stdAct_apply]
    by_cases h1 : d₁ ≤ j.1 <;> by_cases h2 : d₂ ≤ j.1
    · rw [dite_eq_left h1, dite_eq_left h2]
      by_cases h12 : d₁ + d₂ ≤ j.1
      · have hd2 : d₂ ≤ j.1 - d₁ := by omega
        have hd1 : d₁ ≤ j.1 - d₂ := by omega
        rw [dite_eq_left hd2, dite_eq_left hd1]
        have hsub : (⟨j.1 - d₁ - d₂, by omega⟩ : Fin ℓ) = ⟨j.1 - d₂ - d₁, by omega⟩ := by
          ext; dsimp; omega
        rw [hsub, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
          nat_choose_mul_choose_symm j.1 d₁ d₂]
      · have hd2 : ¬ d₂ ≤ j.1 - d₁ := by omega
        have hd1 : ¬ d₁ ≤ j.1 - d₂ := by omega
        rw [dite_eq_right hd2, dite_eq_right hd1, mul_zero, mul_zero]
    · have hd2 : ¬ d₂ ≤ j.1 - d₁ := by omega
      rw [dite_eq_left h1, dite_eq_right h2, dite_eq_right hd2, mul_zero]
    · have hd1 : ¬ d₁ ≤ j.1 - d₂ := by omega
      rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right hd1, mul_zero]
    · rw [dite_eq_right h1, dite_eq_right h2]
  act_prime_pow r := LinearMap.ext fun x => funext fun j => by
    conv_lhs => rw [pi_eq_sum_single x, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, stdAct_pow_prime_pow_single hp ℓ r i p]
    split_ifs with hlt
    · have hp1 : 1 ≤ p := hp.one_le
      have hlt_mod : (i.1 / p ^ r) % p < p := Nat.mod_lt (i.1 / p ^ r) hp.pos
      let t₀ : ℕ := (p - 1) - (i.1 / p ^ r) % p
      have ht₀_lt : t₀ < p := by dsimp only [t₀]; omega
      have hdvd : (i.1 / p ^ r + t₀ + 1 : ℕ) = p * ((i.1 / p ^ r) / p + 1) := by
        have hmod := Nat.div_add_mod (i.1 / p ^ r) p
        rw [Nat.mul_add, mul_one]
        dsimp only [t₀]
        omega
      have hprod0 : ∏ t ∈ Finset.range p, ((i.1 / p ^ r + t + 1 : ℕ) : K) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr ht₀_lt) ?_
        rw [hdvd, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul]
      rw [hprod0, zero_smul, Pi.zero_apply, mul_zero]
    · simp

/-- Explicit formula for `(stdAct ℓ q₀) ^ m` applied to `x : Fin ℓ → K`. -/
lemma stdAct_pow_prime_pow_apply {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (ℓ r : ℕ) :
    ∀ (m : ℕ) (x : Fin ℓ → K) (j : Fin ℓ),
      ((stdAct ℓ (p ^ r)) ^ m) x j =
        if h : m * p ^ r ≤ j.1 then
          (∏ t ∈ Finset.range m, ((j.1 / p ^ r - t : ℕ) : K)) *
            x ⟨j.1 - m * p ^ r, by omega⟩
        else 0
  | 0, x, j => by simp
  | m + 1, x, j => by
      rw [pow_succ', mul_apply_eq_comp, stdAct_apply]
      by_cases hq : p ^ r ≤ j.1
      · rw [dite_eq_left hq, stdAct_pow_prime_pow_apply hp ℓ r m x ⟨j.1 - p ^ r, by omega⟩]
        by_cases hm : m * p ^ r ≤ j.1 - p ^ r
        · have hm1 : (m + 1) * p ^ r ≤ j.1 := by rw [Nat.add_mul, one_mul]; omega
          rw [dite_eq_left hm, dite_eq_left hm1]
          have hch : ((j.1.choose (p ^ r) : ℕ) : K) = ((j.1 / p ^ r : ℕ) : K) := by
            have hjeq : j.1 = (j.1 - p ^ r) + p ^ r := (Nat.sub_add_cancel hq).symm
            conv_lhs => rw [hjeq]
            rw [choose_add_prime_pow_cast hp (j.1 - p ^ r) r]
            have hdiv : (j.1 - p ^ r) / p ^ r + 1 = j.1 / p ^ r := by
              have hq_pos : 0 < p ^ r := pow_pos hp.pos r
              have h1 : 1 ≤ j.1 / p ^ r := Nat.div_pos hq hq_pos
              have h2 := Nat.div_add_mod j.1 (p ^ r)
              have h3 := Nat.mod_lt j.1 hq_pos
              have hsub : j.1 - p ^ r = (j.1 / p ^ r - 1) * p ^ r + j.1 % p ^ r := by
                calc j.1 - p ^ r = (p ^ r * (j.1 / p ^ r) + j.1 % p ^ r) - p ^ r := by rw [h2]
                  _ = ((j.1 / p ^ r - 1 + 1) * p ^ r + j.1 % p ^ r) - p ^ r := by
                      rw [Nat.sub_add_cancel h1, mul_comm]
                  _ = ((j.1 / p ^ r - 1) * p ^ r + j.1 % p ^ r + p ^ r) - p ^ r := by
                      rw [Nat.add_mul, one_mul]; ring_nf
                  _ = (j.1 / p ^ r - 1) * p ^ r + j.1 % p ^ r := Nat.add_sub_cancel _ _
              rw [hsub, add_comm ((j.1 / p ^ r - 1) * p ^ r), Nat.add_mul_div_right _ _ hq_pos,
                Nat.div_eq_of_lt h3, zero_add]
              omega
            rw [hdiv]
          have hdiv_sub : ∀ t : ℕ, (j.1 - p ^ r) / p ^ r - t = j.1 / p ^ r - (t + 1) := by
            intro t
            have hq_pos : 0 < p ^ r := pow_pos hp.pos r
            have h1 : 1 ≤ j.1 / p ^ r := Nat.div_pos hq hq_pos
            have h2 := Nat.div_add_mod j.1 (p ^ r)
            have h3 := Nat.mod_lt j.1 hq_pos
            have hsub : j.1 - p ^ r = (j.1 / p ^ r - 1) * p ^ r + j.1 % p ^ r := by
              calc j.1 - p ^ r = (p ^ r * (j.1 / p ^ r) + j.1 % p ^ r) - p ^ r := by rw [h2]
                _ = ((j.1 / p ^ r - 1 + 1) * p ^ r + j.1 % p ^ r) - p ^ r := by
                    rw [Nat.sub_add_cancel h1, mul_comm]
                _ = ((j.1 / p ^ r - 1) * p ^ r + j.1 % p ^ r + p ^ r) - p ^ r := by
                    rw [Nat.add_mul, one_mul]; ring_nf
                _ = (j.1 / p ^ r - 1) * p ^ r + j.1 % p ^ r := Nat.add_sub_cancel _ _
            rw [hsub, add_comm ((j.1 / p ^ r - 1) * p ^ r), Nat.add_mul_div_right _ _ hq_pos,
              Nat.div_eq_of_lt h3, zero_add]
            omega
          have hfin : (⟨j.1 - p ^ r - m * p ^ r, by omega⟩ : Fin ℓ) =
              ⟨j.1 - (m + 1) * p ^ r, by omega⟩ := by
            ext; dsimp only; rw [Nat.add_mul, one_mul]; omega
          simp_rw [hdiv_sub]
          rw [hfin, ← mul_assoc]
          congr 1
          rw [Finset.prod_range_succ' (fun t => ((j.1 / p ^ r - t : ℕ) : K)) m, Nat.sub_zero,
            ← hch, mul_comm]
        · have hm1 : ¬ (m + 1) * p ^ r ≤ j.1 := by rw [Nat.add_mul, one_mul]; omega
          rw [dite_eq_right hm, dite_eq_right hm1, mul_zero]
      · have hm1 : ¬ (m + 1) * p ^ r ≤ j.1 := by rw [Nat.add_mul, one_mul]; omega
        rw [dite_eq_right hq, dite_eq_right hm1]

/-- **Standard module cohomology vanishing** via explicit `p`-block contraction. -/
lemma stdDPMod_vanishes {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (ℓ b r : ℕ) (h : ℤ) (hh : h < (2 * b + ℓ : ℤ) - (p ^ r : ℤ)) :
    dpModVanishes (stdDPMod K hp ℓ b) r h := by
  let q₀ : ℕ := p ^ r
  have hq₀_pos : 0 < q₀ := pow_pos hp.pos r
  have hq₀_eq : (q₀ : ℤ) = ((p ^ r : ℕ) : ℤ) := rfl
  have hq₀_int : (q₀ : ℤ) = (p : ℤ) ^ r := by simp [q₀]
  rintro ⟨a, c⟩ ⟨ha_wt, hc_wt⟩ hcyc
  dsimp only at ha_wt hc_wt
  have ha_cyc : stdAct ℓ q₀ a = 0 := congrArg Prod.snd hcyc
  have hc_cyc : ((stdAct ℓ q₀) ^ (p - 1)) c = 0 := congrArg Prod.fst hcyc
  have hcast_ne : ∀ n : ℕ, n % p ≠ 0 → (n : K) ≠ 0 := by
    intro n hn h0
    exact hn (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff K p n).mp h0))
  have hcoeff_ne : ∀ j : ℕ, (j / q₀) % p = p - 1 →
      ∏ t ∈ Finset.range (p - 1), ((j / q₀ - t : ℕ) : K) ≠ 0 := by
    intro j hj
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have ht_lt : t < p - 1 := Finset.mem_range.mp ht
    refine hcast_ne (j / q₀ - t) ?_
    have hmod_div := Nat.div_add_mod (j / q₀) p
    have hle : p - 1 ≤ j / q₀ := (Nat.mod_le (j / q₀) p).trans' (by rw [hj])
    have heq : j / q₀ - t = p * ((j / q₀) / p) + (p - 1 - t) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 - t < p)]
    omega
  have hc_zero_of_mod : ∀ i : Fin ℓ, (i.1 / q₀) % p = 0 → i.1 + (p - 1) * q₀ < ℓ → c i = 0 := by
    intro i hi_mod hlt
    let j : Fin ℓ := ⟨i.1 + (p - 1) * q₀, hlt⟩
    have hj_div : j.1 / q₀ = i.1 / q₀ + (p - 1) := by
      simpa [j] using Nat.add_mul_div_right i.1 (p - 1) hq₀_pos
    have hj_mod : (j.1 / q₀) % p = p - 1 := by
      rw [hj_div, Nat.add_mod, hi_mod, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
    have h0 := congrFun hc_cyc j
    rw [Pi.zero_apply, stdAct_pow_prime_pow_apply hp ℓ r (p - 1) c j] at h0
    have hle : (p - 1) * q₀ ≤ j.1 := by dsimp [j]; omega
    rw [dite_eq_left hle] at h0
    have hsub : (⟨j.1 - (p - 1) * q₀, by omega⟩ : Fin ℓ) = i := by
      ext; dsimp [j]; omega
    rw [hsub] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hcoeff_ne j.1 hj_mod)
  have hc_zero_of_ge : ∀ i : Fin ℓ, (i.1 / q₀) % p = 0 → ℓ ≤ i.1 + (p - 1) * q₀ → c i = 0 := by
    intro i _ hge
    apply hc_wt i
    change 2 * ((b + i.1 : ℕ) : ℤ) + ((p : ℤ) - 2) * (q₀ : ℤ) ≠ h
    intro heq
    have hp_ge : (1 : ℤ) ≤ (p : ℤ) - 1 := by
      have := hp.two_le; omega
    have h1 : (2 * b : ℤ) + ((p : ℤ) - 2) * (q₀ : ℤ) ≤ h := by
      rw [← heq]; omega
    have h2 : (2 * b + 2 * ℓ : ℤ) - (p : ℤ) * (q₀ : ℤ) ≤ h := by
      rw [← heq]
      push_cast
      have hge' : (ℓ : ℤ) ≤ (i.1 : ℤ) + ((p : ℤ) - 1) * (q₀ : ℤ) := by
        have := hp.one_le
        exact_mod_cast hge
      linarith
    rw [hq₀_eq] at h1 h2
    linarith
  have hc_zero : ∀ i : Fin ℓ, (i.1 / q₀) % p = 0 → c i = 0 := by
    intro i hi
    by_cases hlt : i.1 + (p - 1) * q₀ < ℓ
    · exact hc_zero_of_mod i hi hlt
    · exact hc_zero_of_ge i hi (by omega)
  let y₀ : Fin ℓ → K := fun i =>
    if hlt : i.1 + q₀ < ℓ then
      if (i.1 / q₀ + 1) % p ≠ 0 then
        ((i.1 / q₀ + 1 : ℕ) : K)⁻¹ * c ⟨i.1 + q₀, hlt⟩
      else 0
    else 0
  let y₁ : Fin ℓ → K := fun i =>
    if hlt : i.1 + (p - 1) * q₀ < ℓ then
      if (i.1 / q₀) % p = 0 then
        (∏ t ∈ Finset.range (p - 1), (((i.1 + (p - 1) * q₀) / q₀ - t : ℕ) : K))⁻¹ *
          a ⟨i.1 + (p - 1) * q₀, hlt⟩
      else 0
    else 0
  refine ⟨(y₀, y₁), ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    dsimp only [y₀]
    split_ifs with hlt hmod
    · have hne : 2 * ((b + (i.1 + q₀) : ℕ) : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) ≠ h := by
        change 2 * ((b + i.1 : ℕ) : ℤ) ≠ h - ((p ^ (r + 1) : ℕ) : ℤ) at hi
        rw [pow_succ'] at hi
        push_cast at hi ⊢
        rw [← hq₀_eq, Nat.cast_pow]
        intro heq
        apply hi
        linarith
      rw [hc_wt ⟨i.1 + q₀, hlt⟩ hne, mul_zero]
    · rfl
    · rfl
  · intro i hi
    dsimp only [y₁]
    split_ifs with hlt hmod
    · have hne : 2 * ((b + (i.1 + (p - 1) * q₀) : ℕ) : ℤ) ≠ h := by
        change 2 * ((b + i.1 : ℕ) : ℤ) + ((p : ℤ) - 2) * ((p ^ r : ℕ) : ℤ) ≠
          h - ((p ^ (r + 1) : ℕ) : ℤ) at hi
        rw [pow_succ'] at hi
        have hp1 : 1 ≤ p := hp.one_le
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1]
        push_cast at hi ⊢
        rw [← hq₀_eq, Nat.cast_pow]
        intro heq
        apply hi
        linarith
      rw [ha_wt ⟨i.1 + (p - 1) * q₀, hlt⟩ hne, mul_zero]
    · rfl
    · rfl
  · ext j
    · change ((stdAct ℓ q₀) ^ (p - 1)) y₁ j = a j
      rw [stdAct_pow_prime_pow_apply hp ℓ r (p - 1) y₁ j]
      by_cases hj_mod : (j.1 / q₀) % p = p - 1
      · have hp1 : p - 1 ≤ j.1 / q₀ := (Nat.mod_le (j.1 / q₀) p).trans' (by rw [hj_mod])
        have hle : (p - 1) * q₀ ≤ j.1 := by
          have hdiv := Nat.div_add_mod j.1 q₀
          have hmul := Nat.mul_le_mul_left q₀ hp1
          rw [Nat.mul_comm] at hmul
          omega
        rw [dite_eq_left hle]
        let i : Fin ℓ := ⟨j.1 - (p - 1) * q₀, by omega⟩
        have hi_lt : i.1 + (p - 1) * q₀ < ℓ := by dsimp [i]; omega
        have hi_eq : i.1 + (p - 1) * q₀ = j.1 := by dsimp [i]; omega
        have hi_div : i.1 / q₀ + (p - 1) = j.1 / q₀ := by
          rw [← hi_eq, Nat.add_mul_div_right i.1 (p - 1) hq₀_pos]
        have hi_mod : (i.1 / q₀) % p = 0 := by
          have hmod_div := Nat.div_add_mod (j.1 / q₀) p
          have hieq_div : i.1 / q₀ = p * ((j.1 / q₀) / p) := by omega
          rw [hieq_div, Nat.mul_mod_right]
        dsimp only [y₁]
        rw [dite_eq_left hi_lt, ite_eq_left hi_mod]
        have hprod_eq :
            ∏ t ∈ Finset.range (p - 1), (((i.1 + (p - 1) * q₀) / q₀ - t : ℕ) : K) =
              ∏ t ∈ Finset.range (p - 1), ((j.1 / q₀ - t : ℕ) : K) := by
          rw [hi_eq]
        have hfin : (⟨i.1 + (p - 1) * q₀, hi_lt⟩ : Fin ℓ) = j := Fin.ext hi_eq
        rw [hprod_eq, hfin, ← mul_assoc, mul_inv_cancel₀ (hcoeff_ne j.1 hj_mod), one_mul]
      · have hL0 : (if h : (p - 1) * q₀ ≤ j.1 then
            (∏ t ∈ Finset.range (p - 1), ((j.1 / q₀ - t : ℕ) : K)) *
              y₁ ⟨j.1 - (p - 1) * q₀, by omega⟩
          else 0) = 0 := by
          split_ifs with hle
          · let i : Fin ℓ := ⟨j.1 - (p - 1) * q₀, by omega⟩
            have hi_eq : i.1 + (p - 1) * q₀ = j.1 := by dsimp [i]; omega
            have hi_div : i.1 / q₀ + (p - 1) = j.1 / q₀ := by
              rw [← hi_eq, Nat.add_mul_div_right i.1 (p - 1) hq₀_pos]
            have hi_mod : (i.1 / q₀) % p ≠ 0 := by
              intro h0
              apply hj_mod
              rw [← hi_div, Nat.add_mod, h0, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
            have hy₁0 : y₁ i = 0 := by
              dsimp only [y₁]
              by_cases hlt : i.1 + (p - 1) * q₀ < ℓ
              · rw [dite_eq_left hlt, ite_eq_right hi_mod]
              · rw [dite_eq_right hlt]
            change _ * y₁ i = 0
            rw [hy₁0, mul_zero]
          · rfl
        rw [hL0]
        symm
        by_cases hlt : j.1 + q₀ < ℓ
        · have h0 := congrFun ha_cyc ⟨j.1 + q₀, hlt⟩
          rw [Pi.zero_apply, stdAct_apply] at h0
          have hle : q₀ ≤ j.1 + q₀ := by omega
          rw [dite_eq_left hle] at h0
          have hsub : (⟨j.1 + q₀ - q₀, by omega⟩ : Fin ℓ) = j := by ext; simp
          rw [hsub, choose_add_prime_pow_cast hp j.1 r] at h0
          have hmod1 : (j.1 / q₀ + 1) % p ≠ 0 := by
            intro hm
            apply hj_mod
            have hlt_mod := Nat.mod_lt (j.1 / q₀) hp.pos
            have hmod_eq : ((j.1 / q₀) % p + 1) % p = 0 := by
              rwa [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at hm
            by_cases htop : (j.1 / q₀) % p = p - 1
            · exact htop
            · have hlt_sum : (j.1 / q₀) % p + 1 < p := by omega
              rw [Nat.mod_eq_of_lt hlt_sum] at hmod_eq
              omega
          exact (mul_eq_zero.mp h0).resolve_left (hcast_ne (j.1 / q₀ + 1) hmod1)
        · apply ha_wt j
          change 2 * ((b + j.1 : ℕ) : ℤ) ≠ h
          intro heq
          have h1 : (2 * b : ℤ) ≤ h := by rw [← heq]; omega
          have h2 : (2 * b + 2 * ℓ : ℤ) - 2 * (q₀ : ℤ) ≤ h := by
            rw [← heq]
            have hge' : (ℓ : ℤ) ≤ (j.1 : ℤ) + (q₀ : ℤ) := by
              exact_mod_cast (show ℓ ≤ j.1 + q₀ by omega)
            omega
          rw [hq₀_eq] at h2
          linarith
    · change stdAct ℓ q₀ y₀ j = c j
      have hL1 : stdAct ℓ q₀ y₀ j = ((stdAct ℓ q₀) ^ 1) y₀ j := by simp
      rw [hL1, stdAct_pow_prime_pow_apply hp ℓ r 1 y₀ j]
      simp only [one_mul, Finset.range_one, Finset.prod_singleton, Nat.sub_zero]
      by_cases hj_mod : (j.1 / q₀) % p = 0
      · have hL0 : (if h : q₀ ≤ j.1 then ((j.1 / q₀ : ℕ) : K) * y₀ ⟨j.1 - q₀, by omega⟩ else 0) = 0 := by
          split_ifs with hq
          · have hzero : ((j.1 / q₀ : ℕ) : K) = 0 :=
              (CharP.cast_eq_zero_iff K p _).mpr (Nat.dvd_of_mod_eq_zero hj_mod)
            rw [hzero, zero_mul]
          · rfl
        rw [hL0, hc_zero j hj_mod]
      · have hj_div_pos : 1 ≤ j.1 / q₀ := by
          by_contra h0
          have hdiv0 : j.1 / q₀ = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
          apply hj_mod
          simp [hdiv0]
        have hq : q₀ ≤ j.1 := by
          have hdiv := Nat.div_add_mod j.1 q₀
          have hmul := Nat.mul_le_mul_left q₀ hj_div_pos
          omega
        rw [dite_eq_left hq]
        let i : Fin ℓ := ⟨j.1 - q₀, by omega⟩
        have hi_lt : i.1 + q₀ < ℓ := by dsimp [i]; omega
        have hi_eq : i.1 + q₀ = j.1 := by dsimp [i]; omega
        have hi_div : i.1 / q₀ + 1 = j.1 / q₀ := by
          have := Nat.add_mul_div_right i.1 1 hq₀_pos
          rw [one_mul, hi_eq] at this
          exact this.symm
        dsimp only [y₀]
        rw [dite_eq_left hi_lt, ite_eq_left (by rw [hi_div]; exact hj_mod)]
        have hfin : (⟨i.1 + q₀, hi_lt⟩ : Fin ℓ) = j := Fin.ext hi_eq
        rw [hfin, hi_div, ← mul_assoc, mul_inv_cancel₀ (hcast_ne (j.1 / q₀) hj_mod), one_mul]

end StdDPModSection

/-! ### Section 5: Short exact sequence for `M_ℓ(b) ⊗ K[y]/(y^2)` -/

section StdSESSection

/-- Injection `M_{ℓ+1}(b) → M_ℓ(b) ⊗ K[y]/(y^2)` sending `w^{[i]} ↦ z^{[i]} + y z^{[i-1]}`. -/
def stdSESInj {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (ℓ b : ℕ) :
    DPModHom (stdDPMod K hp (ℓ + 1) b) (tensY K hp (stdDPMod K hp ℓ b)) where
  toLinearMap :=
    { toFun := fun x => Sum.elim (fun j => x ⟨j.1, by omega⟩) (fun j => x ⟨j.1 + 1, by omega⟩)
      map_add' := fun x y => by ext (j | j) <;> rfl
      map_smul' := fun c x => by ext (j | j) <;> rfl }
  map_deg i ab hne := by
    rcases ab with j | j
    · change (Pi.single i (1 : K) : Fin (ℓ + 1) → K) ⟨j.1, by omega⟩ = 0
      have hne' : j.1 ≠ i.1 := by dsimp [stdDPMod, tensY] at hne; omega
      rw [Pi.single_apply, ite_eq_right (by simp [Fin.ext_iff, hne'])]
    · change (Pi.single i (1 : K) : Fin (ℓ + 1) → K) ⟨j.1 + 1, by omega⟩ = 0
      have hne' : j.1 + 1 ≠ i.1 := by dsimp [stdDPMod, tensY] at hne; omega
      rw [Pi.single_apply, ite_eq_right (by simp [Fin.ext_iff, hne'])]
  map_act d := LinearMap.ext fun x => funext fun ab => by
    rcases ab with j | j
    · change (stdAct (ℓ + 1) d x) ⟨j.1, by omega⟩ =
        stdAct ℓ d (fun k => x ⟨k.1, by omega⟩) j
      simp only [stdAct_apply]
    · change (stdAct (ℓ + 1) d x) ⟨j.1 + 1, by omega⟩ =
        tensYAct (stdDPMod K hp ℓ b) d
          (Sum.elim (fun k => x ⟨k.1, by omega⟩) (fun k => x ⟨k.1 + 1, by omega⟩)) (Sum.inr j)
      rw [tensYAct_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
      by_cases hd0 : d = 0
      · subst hd0
        dsimp [stdDPMod]
        simp [stdAct_apply]
      · rw [ite_eq_right hd0]
        change (stdAct (ℓ + 1) d x) ⟨j.1 + 1, by omega⟩ =
          stdAct ℓ d (fun k => x ⟨k.1 + 1, by omega⟩) j +
          stdAct ℓ (d - 1) (fun k => x ⟨k.1, by omega⟩) j
        simp only [stdAct_apply]
        by_cases h1 : d ≤ j.1 + 1
        · rw [dite_eq_left h1]
          by_cases h2 : d ≤ j.1
          · have h3 : d - 1 ≤ j.1 := by omega
            rw [dite_eq_left h2, dite_eq_left h3]
            have hidx1 : (⟨j.1 + 1 - d, by omega⟩ : Fin (ℓ + 1)) = ⟨j.1 - d + 1, by omega⟩ := by
              ext; dsimp; omega
            have hidx2 : (⟨j.1 - (d - 1), by omega⟩ : Fin (ℓ + 1)) = ⟨j.1 - d + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [hidx1, hidx2]
            have hch : (((j.1 + 1).choose d : ℕ) : K) =
                (j.1.choose d : K) + (j.1.choose (d - 1) : K) := by
              have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)).symm
              conv_lhs => rw [hd_eq, Nat.choose_succ_succ, Nat.cast_add]
              rw [Nat.succ_eq_add_one, ← hd_eq, add_comm]
            rw [hch, add_mul]
          · have hdeq : d = j.1 + 1 := by omega
            have h3 : d - 1 ≤ j.1 := by omega
            rw [dite_eq_right h2, dite_eq_left h3, zero_add]
            have hidx1 : (⟨j.1 + 1 - d, by omega⟩ : Fin (ℓ + 1)) = ⟨j.1 - (d - 1), by omega⟩ := by
              ext; dsimp; omega
            have hc1 : (j.1 + 1).choose d = 1 := by rw [hdeq, Nat.choose_self]
            have hc2 : j.1.choose (d - 1) = 1 := by rw [hdeq, Nat.add_sub_cancel, Nat.choose_self]
            rw [hidx1, hc1, hc2]
        · have h2 : ¬ d ≤ j.1 := by omega
          have h3 : ¬ d - 1 ≤ j.1 := by omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, add_zero]

/-- Surjection `M_ℓ(b) ⊗ K[y]/(y^2) → M_{ℓ-1}(b+1)` sending `z^{[j+1]} ↦ tilde z^{[j]}` and `y z^{[j]} ↦ -tilde z^{[j]}`. -/
def stdSESSurj {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (ℓ b : ℕ) :
    DPModHom (tensY K hp (stdDPMod K hp ℓ b)) (stdDPMod K hp (ℓ - 1) (b + 1)) where
  toLinearMap :=
    { toFun := fun y j => y (Sum.inl ⟨j.1 + 1, by omega⟩) - y (Sum.inr ⟨j.1, by omega⟩)
      map_add' := fun y₁ y₂ => by
        ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun c y => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_deg ab j hne := by
    rcases ab with i | i
    · change (Pi.single (Sum.inl i : Fin ℓ ⊕ Fin ℓ) (1 : K) : Fin ℓ ⊕ Fin ℓ → K)
          (Sum.inl ⟨j.1 + 1, by omega⟩) -
          (Pi.single (Sum.inl i : Fin ℓ ⊕ Fin ℓ) (1 : K) : Fin ℓ ⊕ Fin ℓ → K)
            (Sum.inr ⟨j.1, by omega⟩) = 0
      rw [Pi.single_apply, Pi.single_apply]
      have h1 : (Sum.inl ⟨j.1 + 1, by omega⟩ : Fin ℓ ⊕ Fin ℓ) ≠ Sum.inl i := by
        intro heq
        apply hne
        have hi : j.1 + 1 = i.1 := Fin.ext_iff.mp (Sum.inl.inj heq)
        dsimp [stdDPMod, tensY]; omega
      have h2 : (Sum.inr ⟨j.1, by omega⟩ : Fin ℓ ⊕ Fin ℓ) ≠ Sum.inl i := by simp
      rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
    · change (Pi.single (Sum.inr i : Fin ℓ ⊕ Fin ℓ) (1 : K) : Fin ℓ ⊕ Fin ℓ → K)
          (Sum.inl ⟨j.1 + 1, by omega⟩) -
          (Pi.single (Sum.inr i : Fin ℓ ⊕ Fin ℓ) (1 : K) : Fin ℓ ⊕ Fin ℓ → K)
            (Sum.inr ⟨j.1, by omega⟩) = 0
      rw [Pi.single_apply, Pi.single_apply]
      have h1 : (Sum.inl ⟨j.1 + 1, by omega⟩ : Fin ℓ ⊕ Fin ℓ) ≠ Sum.inr i := by simp
      have h2 : (Sum.inr ⟨j.1, by omega⟩ : Fin ℓ ⊕ Fin ℓ) ≠ Sum.inr i := by
        intro heq
        apply hne
        have hi : j.1 = i.1 := Fin.ext_iff.mp (Sum.inr.inj heq)
        dsimp [stdDPMod, tensY]; omega
      rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
  map_act d := LinearMap.ext fun y => funext fun j => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hd0 : d = 0
    · subst hd0
      change tensYAct (stdDPMod K hp ℓ b) 0 y (Sum.inl ⟨j.1 + 1, by omega⟩) -
          tensYAct (stdDPMod K hp ℓ b) 0 y (Sum.inr ⟨j.1, by omega⟩) =
        stdAct (ℓ - 1) 0 (fun k => y (Sum.inl ⟨k.1 + 1, by omega⟩) - y (Sum.inr ⟨k.1, by omega⟩)) j
      rw [tensYAct_inl, tensYAct_inr]
      dsimp [stdDPMod]
      simp [stdAct_apply]
    · change (tensYAct (stdDPMod K hp ℓ b) d y) (Sum.inl ⟨j.1 + 1, by omega⟩) -
          (tensYAct (stdDPMod K hp ℓ b) d y) (Sum.inr ⟨j.1, by omega⟩) =
        stdAct (ℓ - 1) d (fun k => y (Sum.inl ⟨k.1 + 1, by omega⟩) - y (Sum.inr ⟨k.1, by omega⟩)) j
      rw [tensYAct_inl, tensYAct_inr, ite_eq_right hd0]
      change stdAct ℓ d (y ∘ Sum.inl) ⟨j.1 + 1, by omega⟩ -
          (stdAct ℓ d (y ∘ Sum.inr) ⟨j.1, by omega⟩ +
            stdAct ℓ (d - 1) (y ∘ Sum.inl) ⟨j.1, by omega⟩) =
        stdAct (ℓ - 1) d (fun k => y (Sum.inl ⟨k.1 + 1, by omega⟩) - y (Sum.inr ⟨k.1, by omega⟩)) j
      simp only [stdAct_apply]
      by_cases h1 : d ≤ j.1 + 1
      · rw [dite_eq_left h1]
        by_cases h2 : d ≤ j.1
        · have h3 : d - 1 ≤ j.1 := by omega
          rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left h3]
          have hidx1 : (⟨j.1 + 1 - d, by omega⟩ : Fin ℓ) = ⟨j.1 - d + 1, by omega⟩ := by
            ext; dsimp; omega
          have hidx2 : (⟨j.1 - (d - 1), by omega⟩ : Fin ℓ) = ⟨j.1 - d + 1, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx1, hidx2]
          have hch : (((j.1 + 1).choose d : ℕ) : K) =
              (j.1.choose d : K) + (j.1.choose (d - 1) : K) := by
            have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)).symm
            conv_lhs => rw [hd_eq, Nat.choose_succ_succ, Nat.cast_add]
            rw [Nat.succ_eq_add_one, ← hd_eq, add_comm]
          rw [hch]
          dsimp only [Function.comp_def]
          ring
        · have hdeq : d = j.1 + 1 := by omega
          have h3 : d - 1 ≤ j.1 := by omega
          rw [dite_eq_right h2, dite_eq_right h2, dite_eq_left h3, zero_add]
          have hidx : (⟨j.1 + 1 - d, by omega⟩ : Fin ℓ) = ⟨j.1 - (d - 1), by omega⟩ := by
            ext; dsimp; omega
          have hc1 : (j.1 + 1).choose d = 1 := by rw [hdeq, Nat.choose_self]
          have hc2 : j.1.choose (d - 1) = 1 := by rw [hdeq, Nat.add_sub_cancel, Nat.choose_self]
          rw [hidx, hc1, hc2]
          ring
      · have h2 : ¬ d ≤ j.1 := by omega
        have h3 : ¬ d - 1 ≤ j.1 := by omega
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right h3]
        ring

/-- Short exact sequence `0 → M_{ℓ+1}(b) → M_ℓ(b) ⊗ K[y]/(y^2) → M_{ℓ-1}(b+1) → 0`. -/
def stdSES {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : ℕ) :
    DPModSES (stdDPMod K hp (ℓ + 1) b) (tensY K hp (stdDPMod K hp ℓ b))
      (stdDPMod K hp (ℓ - 1) (b + 1)) where
  inj := stdSESInj hp ℓ b
  surj := stdSESSurj hp ℓ b
  hinj x₁ x₂ h := by
    ext i
    by_cases hi : i.1 < ℓ
    · exact congrFun h (Sum.inl ⟨i.1, hi⟩)
    · have hieq : i.1 = ℓ := by omega
      have h' := congrFun h (Sum.inr ⟨ℓ - 1, by omega⟩)
      have hfin : (⟨ℓ - 1 + 1, by omega⟩ : Fin (ℓ + 1)) = i := by
        ext; dsimp; omega
      simpa [stdSESInj, hfin] using h'
  hsurj z := by
    refine ⟨Sum.elim (fun k => if hk : 0 < k.1 then z ⟨k.1 - 1, by omega⟩ else 0) (fun _ => 0), ?_⟩
    ext j
    simp [stdSESSurj]
  exact y := by
    constructor
    · intro hy
      let x : Fin (ℓ + 1) → K := fun i =>
        if hi : i.1 < ℓ then y (Sum.inl ⟨i.1, hi⟩) else y (Sum.inr ⟨ℓ - 1, by omega⟩)
      refine ⟨x, ?_⟩
      ext (k | k)
      · change x ⟨k.1, by omega⟩ = y (Sum.inl k)
        dsimp only [x]
        rw [dite_eq_left k.isLt]
      · change x ⟨k.1 + 1, by omega⟩ = y (Sum.inr k)
        dsimp only [x]
        by_cases hk : k.1 + 1 < ℓ
        · rw [dite_eq_left hk]
          have h0 := congrFun hy ⟨k.1, by omega⟩
          dsimp [stdSESSurj] at h0
          exact sub_eq_zero.mp h0
        · rw [dite_eq_right hk]
          have hfin : (⟨ℓ - 1, by omega⟩ : Fin ℓ) = k := by
            ext; dsimp; omega
          rw [hfin]
    · rintro ⟨x, rfl⟩
      ext j
      change x ⟨j.1 + 1, by omega⟩ - x ⟨j.1 + 1, by omega⟩ = 0
      ring

/-- Vanishing for `tensYIter k (stdDPMod K hp ℓ b)` for all `k`, `ℓ ≥ 1`, `b`. -/
lemma tensYIter_stdDPMod_vanishes {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (r : ℕ) :
    ∀ (k ℓ b : ℕ), 1 ≤ ℓ → ∀ h : ℤ, h < (2 * b + ℓ + k : ℤ) - (p ^ r : ℤ) →
      dpModVanishes (tensYIter K hp k (stdDPMod K hp ℓ b)) r h
  | 0, ℓ, b, _, h, hh =>
      stdDPMod_vanishes hp ℓ b r h (by simpa using hh)
  | k + 1, ℓ, b, hℓ, h, hh => by
      have hS := tensYIterSES (K := K) hp k (stdSES hp hℓ b)
      refine dpMod_ses_vanishes hp hS h ?_ ?_
      · refine tensYIter_stdDPMod_vanishes hp r k (ℓ + 1) b (by omega) h ?_
        omega
      · by_cases hℓ1 : ℓ = 1
        · subst hℓ1
          have hempty : IsEmpty (tensYType k (Fin 0)) :=
            tensYType_isEmpty k (Fin 0) Fin.isEmpty
          exact @dpModVanishes_of_isEmpty K _ p (tensYType k (Fin 0)) _ _
            (tensYIter K hp k (stdDPMod K hp 0 (b + 1))) hempty r h
        · refine tensYIter_stdDPMod_vanishes hp r k (ℓ - 1) (b + 1) (by omega) h ?_
          omega

end StdSESSection

/-! ### Section 6: Square-zero algebra module `algDPMod` and isomorphism to `tensYIter` -/

section AlgDPModSection

/-- Linear map `act d` on `Finset (Fin s) → K` given by multiplication with `divPow 1 d`. -/
def algAct (K : Type*) [CommRing K] (s d : ℕ) :
    (Finset (Fin s) → K) →ₗ[K] (Finset (Fin s) → K) where
  toFun x T := (divPow (fun _ : Fin s => (1 : K)) d * ⟨x⟩).coeff T
  map_add' x y := by
    ext T
    have hxy : (⟨x + y⟩ : SqZeroAlg K s) = ⟨x⟩ + ⟨y⟩ := rfl
    rw [hxy, mul_add, SqZeroAlg.add_coeff, Pi.add_apply]
  map_smul' r x := by
    ext T
    have hrx : (⟨r • x⟩ : SqZeroAlg K s) = r • ⟨x⟩ := rfl
    rw [hrx, mul_smul_comm, SqZeroAlg.smul_coeff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

lemma algAct_apply {K : Type*} [CommRing K] {s d : ℕ} (x : Finset (Fin s) → K)
    (T : Finset (Fin s)) :
    algAct K s d x T = (divPow (fun _ : Fin s => (1 : K)) d * ⟨x⟩).coeff T := rfl

lemma algAct_pow_apply {K : Type*} [CommRing K] (s d : ℕ) :
    ∀ (k : ℕ) (x : Finset (Fin s) → K) (T : Finset (Fin s)),
      ((algAct K s d) ^ k) x T = ((divPow (fun _ : Fin s => (1 : K)) d) ^ k * ⟨x⟩).coeff T
  | 0, x, T => by simp
  | k + 1, x, T => by
      rw [pow_succ', mul_apply_eq_comp, algAct_apply]
      have hx : (⟨((algAct K s d) ^ k) x⟩ : SqZeroAlg K s) =
          (divPow (fun _ : Fin s => (1 : K)) d) ^ k * ⟨x⟩ := by
        ext U; exact algAct_pow_apply s d k x U
      rw [hx, ← mul_assoc, ← pow_succ']

/-- `SqZeroAlg K s` as a `DPMod K p (Finset (Fin s))`. -/
def algDPMod (K : Type*) [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) (s : ℕ) :
    DPMod K p (Finset (Fin s)) where
  deg S := S.card
  act := algAct K s
  act_zero := LinearMap.ext fun x => funext fun T => by
    simp [algAct_apply]
  act_deg d S T hne := by
    have h1 : (⟨Pi.single S (1 : K)⟩ : SqZeroAlg K s) = SqZeroAlg.monom S := by
      ext U; simp [Pi.single_apply, eq_comm]
    have hm : (SqZeroAlg.monom S : SqZeroAlg K s).IsHomog S.card := by
      intro U hU
      simp only [SqZeroAlg.monom_coeff]
      split_ifs with hUS
      · exfalso; exact hU (congrArg Finset.card hUS)
      · rfl
    have hhom := (divPow_isHomog (fun _ : Fin s => (1 : K)) d).mul hm
    rw [algAct_apply, h1]
    exact hhom T (by omega)
  act_comm d₁ d₂ := LinearMap.ext fun x => funext fun T => by
    simp only [LinearMap.comp_apply, algAct_apply]
    have hmul : ∀ d a,
        (⟨algAct K s d a⟩ : SqZeroAlg K s) = divPow (fun _ : Fin s => (1 : K)) d * ⟨a⟩ :=
      fun _ _ => rfl
    rw [hmul, hmul, ← mul_assoc, ← mul_assoc, mul_comm (divPow _ d₁) (divPow _ d₂)]
  act_prime_pow r := LinearMap.ext fun x => funext fun T => by
    rw [algAct_pow_apply, divPow_pow_char_eq_zero hp _ (Nat.one_le_pow r p hp.pos),
      zero_mul, SqZeroAlg.zero_coeff, LinearMap.zero_apply, Pi.zero_apply]

/-- `algDPMod K hp 0 ≅ stdDPMod K hp 1 0`. -/
def algDPModZeroIso {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) :
    DPModIso (algDPMod K hp 0) (stdDPMod K hp 1 0) :=
  let σ : Finset (Fin 0) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ∅
      left_inv := fun S => (Finset.eq_empty_of_isEmpty S).symm
      right_inv := fun i => Subsingleton.elim 0 i }
  DPModIso.ofEquiv σ
    (fun S => by
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simp [algDPMod, stdDPMod])
    (fun d x j => by
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      change stdAct 1 d (x ∘ σ.symm) 0 = algAct K 0 d x (σ.symm 0)
      have hsig : σ.symm 0 = (∅ : Finset (Fin 0)) := rfl
      rw [hsig, stdAct_apply, algAct_apply]
      by_cases hd : d = 0
      · subst hd; simp [hsig]
      · have hgt : 0 < d := Nat.pos_of_ne_zero hd
        rw [dite_eq_right (by simp [hd]), divPow_eq_zero_of_lt _ hgt, zero_mul,
          SqZeroAlg.zero_coeff])

/-- Splitting `divPow (fun _ : Fin (s + 1) => 1) d` along `Fin.last s`. -/
lemma divPow_ones_succ {K : Type*} [CommRing K] (s d : ℕ) :
    divPow (fun _ : Fin (s + 1) => (1 : K)) d =
      embAlg (divPow (fun _ : Fin s => (1 : K)) d) +
        (if d = 0 then 0 else embAlg (divPow (fun _ : Fin s => (1 : K)) (d - 1)) *
          SqZeroAlg.var (Fin.last s)) := by
  let u : Fin (s + 1) → K := fun a => if a = Fin.last s then 0 else 1
  let w : Fin (s + 1) → K := fun a => if a = Fin.last s then 1 else 0
  have huw : (fun _ : Fin (s + 1) => (1 : K)) = u + w := by
    ext a; dsimp [u, w]; split_ifs <;> simp
  have hdiv_u : ∀ a, divPow u a = embAlg (divPow (fun _ : Fin s => (1 : K)) a) := by
    intro a
    ext T
    rw [divPow_coeff, embAlg_coeff, divPow_coeff]
    by_cases hlast : Fin.last s ∈ T
    · rw [ite_eq_left hlast]
      split_ifs with hT
      · exact Finset.prod_eq_zero hlast (by simp [u])
      · rfl
    · rw [ite_eq_right hlast, card_dropLast_of_notMem hlast]
      split_ifs with hT
      · have hprod : ∏ k ∈ T, u k = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hne : k ≠ Fin.last s := fun h => hlast (h ▸ hk)
            simp [u, hne]
        rw [hprod, Finset.prod_const_one]
      · rfl
  have hdiv_w0 : divPow w 0 = 1 := divPow_zero w
  have hdiv_w1 : divPow w 1 = SqZeroAlg.var (Fin.last s) := by
    ext T
    rw [divPow_coeff, SqZeroAlg.var_coeff]
    by_cases hT : T = {Fin.last s}
    · subst hT; simp [w]
    · rw [ite_eq_right hT]
      split_ifs with h1
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
        have hk : k ≠ Fin.last s := fun h => hT (by subst h; rfl)
        simp [w, hk]
      · rfl
  have hdiv_w2 : ∀ b, 2 ≤ b → divPow w b = 0 := by
    intro b hb
    ext T
    rw [divPow_coeff, SqZeroAlg.zero_coeff]
    split_ifs with hT
    · have hne : (T.erase (Fin.last s)).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.pred_card_le_card_erase (s := T) (a := Fin.last s)
        omega
      obtain ⟨k, hk⟩ := hne
      have hkT : k ∈ T := Finset.mem_of_mem_erase hk
      have hkne : k ≠ Fin.last s := (Finset.mem_erase.mp hk).1
      exact Finset.prod_eq_zero hkT (by simp [w, hkne])
    · rfl
  rw [huw, divPow_add]
  by_cases hd0 : d = 0
  · subst hd0
    simp [hdiv_u, hdiv_w0]
  · rw [ite_eq_right hd0]
    have hd1 : d - 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hd2 : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hsum :
        ∑ a ∈ Finset.range (d + 1), divPow u a * divPow w (d - a) =
          divPow u d * divPow w 0 + divPow u (d - 1) * divPow w 1 := by
      have hsplit : ({d, d - 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsplit]
      · rw [Finset.sum_pair (by omega : d ≠ d - 1), Nat.sub_self, show d - (d - 1) = 1 by omega]
      · intro a ha hnot
        have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hne0 : a ≠ d := fun h => hnot (by simp [h])
        have hne1 : a ≠ d - 1 := fun h => hnot (by simp [h])
        have hge2 : 2 ≤ d - a := by omega
        rw [hdiv_w2 (d - a) hge2, mul_zero]
    rw [hsum, hdiv_u d, hdiv_u (d - 1), hdiv_w0, hdiv_w1, mul_one]

/-- `algDPMod K hp (s + 1) ≅ tensY (algDPMod K hp s)`. -/
def algDPModSuccIso {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) (s : ℕ) :
    DPModIso (algDPMod K hp (s + 1)) (tensY K hp (algDPMod K hp s)) :=
  let σ : Finset (Fin (s + 1)) ≃ Finset (Fin s) ⊕ Finset (Fin s) :=
    { toFun := fun T => if Fin.last s ∈ T then Sum.inr (dropLast T) else Sum.inl (dropLast T)
      invFun := fun
        | Sum.inl S => S.map Fin.castSuccEmb
        | Sum.inr S => insert (Fin.last s) (S.map Fin.castSuccEmb)
      left_inv := fun T => by
        by_cases hlast : Fin.last s ∈ T
        · simp only [ite_eq_left hlast]
          ext a
          simp only [Finset.mem_insert, Finset.mem_map, mem_dropLast, Fin.castSuccEmb_apply]
          constructor
          · rintro (rfl | ⟨k, hk, rfl⟩)
            · exact hlast
            · exact hk
          · intro ha
            by_cases h : a = Fin.last s
            · exact Or.inl h
            · exact Or.inr ⟨a.castPred h, by simpa [Fin.castSucc_castPred a h] using ha,
                Fin.castSucc_castPred a h⟩
        · simp only [ite_eq_right hlast]
          exact map_castSucc_dropLast_of_notMem hlast
      right_inv := fun
        | Sum.inl S => by
            have hnot : Fin.last s ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
            simp [hnot, dropLast_map_castSucc]
        | Sum.inr S => by
            have hmem : Fin.last s ∈ insert (Fin.last s) (S.map Fin.castSuccEmb) :=
              Finset.mem_insert_self _ _
            have hdrop : dropLast (insert (Fin.last s) (S.map Fin.castSuccEmb)) = S := by
              ext k
              simp [mem_dropLast, Fin.castSucc_ne_last]
            simp [hmem, hdrop] }
  DPModIso.ofEquiv σ
    (fun T => by
      dsimp only [algDPMod, tensY, σ, Equiv.coe_fn_mk]
      by_cases hlast : Fin.last s ∈ T
      · rw [ite_eq_left hlast, Sum.elim_inr]
        have hsub : T.erase (Fin.last s) = (dropLast T).map Fin.castSuccEmb := by
          ext a
          simp only [Finset.mem_erase, Finset.mem_map, mem_dropLast, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨hane, haT⟩
            exact ⟨a.castPred hane, by simpa [Fin.castSucc_castPred a hane] using haT,
              Fin.castSucc_castPred a hane⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨Fin.castSucc_ne_last k, hk⟩
        have hc := Finset.card_erase_add_one hlast
        rw [hsub, Finset.card_map] at hc
        exact hc
      · rw [ite_eq_right hlast, Sum.elim_inl]
        exact card_dropLast_of_notMem hlast)
    (fun d x ab => by
      let x₀ : SqZeroAlg K s := ⟨fun S => x (S.map Fin.castSuccEmb)⟩
      let x₁ : SqZeroAlg K s := ⟨fun S => x (insert (Fin.last s) (S.map Fin.castSuccEmb))⟩
      have hx_eq : (⟨x⟩ : SqZeroAlg K (s + 1)) =
          embAlg x₀ + embAlg x₁ * SqZeroAlg.var (Fin.last s) :=
        sqZeroAlg_decomp_last ⟨x⟩
      let D₀ : ℕ → SqZeroAlg K s := fun k => divPow (fun _ : Fin s => (1 : K)) k
      have hprod :
          divPow (fun _ : Fin (s + 1) => (1 : K)) d * ⟨x⟩ =
            embAlg (D₀ d * x₀) +
              embAlg (D₀ d * x₁ + if d = 0 then 0 else D₀ (d - 1) * x₀) *
                SqZeroAlg.var (Fin.last s) := by
        rw [hx_eq, divPow_ones_succ]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [ite_true, add_zero, D₀, divPow_zero, embAlg_one, one_mul]
        · rw [ite_eq_right hd0]
          have hy2 : SqZeroAlg.var (Fin.last s) * (SqZeroAlg.var (Fin.last s) : SqZeroAlg K (s + 1)) = 0 :=
            SqZeroAlg.var_mul_self _
          calc (embAlg (D₀ d) + embAlg (D₀ (d - 1)) * SqZeroAlg.var (Fin.last s)) *
                (embAlg x₀ + embAlg x₁ * SqZeroAlg.var (Fin.last s))
              = embAlg (D₀ d) * embAlg x₀ +
                  (embAlg (D₀ d) * embAlg x₁ + embAlg (D₀ (d - 1)) * embAlg x₀) *
                    SqZeroAlg.var (Fin.last s) +
                  (embAlg (D₀ (d - 1)) * embAlg x₁) *
                    (SqZeroAlg.var (Fin.last s) * SqZeroAlg.var (Fin.last s)) := by ring
            _ = embAlg (D₀ d * x₀) +
                  embAlg (D₀ d * x₁ + D₀ (d - 1) * x₀) * SqZeroAlg.var (Fin.last s) := by
                  rw [hy2, mul_zero, add_zero, ← embAlg_mul, ← embAlg_mul, ← embAlg_mul,
                    ← embAlg_add]
            _ = embAlg (D₀ d * x₀) +
                  embAlg (D₀ d * x₁ + if d = 0 then 0 else D₀ (d - 1) * x₀) *
                    SqZeroAlg.var (Fin.last s) := by
                  rw [ite_eq_right hd0]
      rcases ab with S | S
      · change tensYAct (algDPMod K hp s) d (x ∘ σ.symm) (Sum.inl S) =
          algAct K (s + 1) d x (σ.symm (Sum.inl S))
        rw [tensYAct_inl, algAct_apply, hprod, SqZeroAlg.add_coeff, embAlg_coeff,
          embAlg_mul_var_last_coeff]
        have hnot : Fin.last s ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        change (algAct K s d (fun U => x (σ.symm (Sum.inl U)))) S = _
        dsimp only [σ, Equiv.coe_fn_symm_mk]
        rw [ite_eq_right hnot, ite_eq_right hnot, add_zero, dropLast_map_castSucc]
        rfl
      · change tensYAct (algDPMod K hp s) d (x ∘ σ.symm) (Sum.inr S) =
          algAct K (s + 1) d x (σ.symm (Sum.inr S))
        rw [tensYAct_inr, algAct_apply, hprod, SqZeroAlg.add_coeff, embAlg_coeff,
          embAlg_mul_var_last_coeff]
        have hmem : Fin.last s ∈ insert (Fin.last s) (S.map Fin.castSuccEmb) :=
          Finset.mem_insert_self _ _
        have hdrop : dropLast (insert (Fin.last s) (S.map Fin.castSuccEmb)) = S := by
          ext k; simp [mem_dropLast, Fin.castSucc_ne_last]
        change (algAct K s d (fun U => x (σ.symm (Sum.inr U)))) S +
            (if d = 0 then 0 else algAct K s (d - 1) (fun U => x (σ.symm (Sum.inl U))) S) = _
        dsimp only [σ, Equiv.coe_fn_symm_mk]
        rw [ite_eq_left hmem, ite_eq_left hmem, zero_add, hdrop]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [ite_true, add_zero, algAct_apply, D₀, divPow_zero, one_mul]
          rfl
        · rw [ite_eq_right hd0, ite_eq_right hd0]
          simp only [algAct_apply, D₀]
          rfl)

/-- `algDPMod K hp s ≅ tensYIter s (stdDPMod K hp 1 0)`. -/
def algDPModIsoTensYIter {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime) :
    ∀ s : ℕ, DPModIso (algDPMod K hp s) (tensYIter K hp s (stdDPMod K hp 1 0))
  | 0 => algDPModZeroIso hp
  | s + 1 =>
      (algDPModSuccIso hp s).trans
        ((tensYIso hp (algDPModIsoTensYIter hp s)).trans
          (tensY_tensYIter_iso hp s (stdDPMod K hp 1 0)))

lemma algDPMod_vanishes {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (s r : ℕ) (h : ℤ) (hh : h < (s : ℤ) + 1 - (p ^ r : ℤ)) :
    dpModVanishes (algDPMod K hp s) r h := by
  refine dpModVanishes_of_iso (algDPModIsoTensYIter hp s) ?_
  refine tensYIter_stdDPMod_vanishes hp r s 1 0 le_rfl h ?_
  omega

end AlgDPModSection

/-! ### Section 7: Bridge to `ExtMod K s 1` and Main Theorem `lem:dpstring` -/

section MainTheorem

/-- Equivalence `ExtMod K s 1 ≃ₗ[K] (Finset (Fin s) → K) × (Finset (Fin s) → K)`
    splitting along `I = ∅` and `I = {0}`. -/
def extModOneEquiv {K : Type*} [CommRing K] (s : ℕ) :
    ExtMod K s 1 ≃ₗ[K] (Finset (Fin s) → K) × (Finset (Fin s) → K) where
  toFun x := (fun S => x (S, ∅), fun S => x (S, {0}))
  invFun ab q := if q.2 = ∅ then ab.1 q.1 else ab.2 q.1
  left_inv x := by
    ext ⟨S, I⟩
    rcases fin1_finset_cases I with rfl | rfl
    · simp
    · simp [Finset.singleton_ne_empty]
  right_inv ab := by
    ext S <;> simp [Finset.singleton_ne_empty]
  map_add' x y := by ext S <;> rfl
  map_smul' c x := by ext S <;> rfl

lemma isDPWeight_iff_algDPMod {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {s r : ℕ} {h : ℤ} {x : ExtMod K s 1} :
    IsDPWeight p r h x ↔ IsDPModWeight (algDPMod K hp s) r h (extModOneEquiv s x) := by
  constructor
  · intro hx
    constructor
    · intro S hne
      apply hx S ∅
      simpa [dpStringWeight, algDPMod] using hne
    · intro S hne
      apply hx S {0}
      simpa [dpStringWeight, algDPMod] using hne
  · rintro ⟨h1, h2⟩ S I hne
    rcases fin1_finset_cases I with rfl | rfl
    · apply h1 S
      simpa [dpStringWeight, algDPMod] using hne
    · apply h2 S
      simpa [dpStringWeight, algDPMod] using hne

lemma dpStringDiff_ones_equiv {K : Type*} [CommRing K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {s r : ℕ} (x : ExtMod K s 1) :
    extModOneEquiv s (dpStringDiff p r (fun _ : Fin s => (1 : K)) x) =
      dpModDiff (algDPMod K hp s) r (extModOneEquiv s x) := by
  have hsign0 : ∀ I : Finset (Fin 1), ExtMod.extSign (0 : Fin 1) I = 1 := by
    intro I
    unfold ExtMod.extSign
    have : I.filter (· < (0 : Fin 1)) = ∅ := by ext k; simp
    rw [this, Finset.card_empty, pow_zero]
  have hins0 : insert (0 : Fin 1) ∅ = ({0} : Finset (Fin 1)) := rfl
  ext S
  · change (dpStringDiff p r (fun _ => (1 : K)) x) (S, ∅) =
      (((algAct K s (p ^ r)) ^ (p - 1)) (fun T => x (T, {0}))) S
    rw [dpStringDiff_apply, Pi.add_apply, ExtMod.mulA_apply, ExtMod.mulA_apply,
      algAct_pow_apply]
    simp only [ExtMod.eps_apply, ExtMod.iota_apply, Finset.notMem_empty, ite_false, mul_zero,
      Finset.sum_const_zero, zero_add, not_false_eq_true, ite_true, hsign0, Int.cast_one,
      one_mul, hins0, SqZeroAlg.mul_coeff]
  · change (dpStringDiff p r (fun _ => (1 : K)) x) (S, {0}) =
      algAct K s (p ^ r) (fun T => x (T, ∅)) S
    rw [dpStringDiff_apply, Pi.add_apply, ExtMod.mulA_apply, ExtMod.mulA_apply, algAct_apply]
    simp only [ExtMod.eps_apply, ExtMod.iota_apply, Finset.mem_singleton_self, ite_true, hsign0,
      Int.cast_one, one_mul, Finset.erase_singleton, not_true_eq_false, ite_false, mul_zero,
      Finset.sum_const_zero, add_zero, SqZeroAlg.mul_coeff]

/-- Normalized Exact Divided-Power String Lemma (`v = fun _ => 1`). -/
theorem dp_string_lemma_normalized {K : Type*} [Field K] {p s r : ℕ} [CharP K p]
    (hp : p.Prime) (h : ℤ) (hh : h < (s : ℤ) + 1 - (p ^ r : ℤ)) :
    dpStringVanishes p r (fun _ : Fin s => (1 : K)) h := by
  intro x hx_wt hx_cyc
  have hcyc : dpModDiff (algDPMod K hp s) r (extModOneEquiv s x) = 0 := by
    rw [← dpStringDiff_ones_equiv hp x, hx_cyc, map_zero]
  obtain ⟨y_ab, hy_wt, hy_eq⟩ :=
    algDPMod_vanishes hp s r h hh (extModOneEquiv s x)
      ((isDPWeight_iff_algDPMod hp).mp hx_wt) hcyc
  refine ⟨(extModOneEquiv s).symm y_ab, ?_, ?_⟩
  · rw [isDPWeight_iff_algDPMod hp, LinearEquiv.apply_symm_apply]
    exact hy_wt
  · apply (extModOneEquiv s).injective
    rw [dpStringDiff_ones_equiv hp, LinearEquiv.apply_symm_apply, hy_eq]

lemma scaleExt_isDPWeight {K : Type*} [Field K] {p r s : ℕ} (w : Fin s → K)
    {h : ℤ} {x : ExtMod K s 1} (hx : IsDPWeight p r h x) :
    IsDPWeight p r h (scaleExt w x) := fun S I hne => by
  simp [hx S I hne]

lemma scaleAlg_divPow_eq {K : Type*} [Field K] {s : ℕ} (c v : Fin s → K) (r : ℕ) :
    scaleAlg c (divPow v r) = divPow (fun k => c k * v k) r := by
  ext T
  simp only [scaleAlg_coeff, divPow_coeff]
  split_ifs
  · rw [← Finset.prod_mul_distrib]
  · rw [mul_zero]

/-- **Lemma `lem:dpstring`** (Exact Divided-Power String Lemma):
    For any field `K` of characteristic `p` (all primes `p`, including `p = 2`), any `r : ℕ`,
    and any linear form `v : Fin s → K` with all coordinates nonzero, the differential
    `D_{L^{[p^r]}} = L^{[p^r]} ε_0 + (L^{[p^r]})^{p-1} ι_0` on `ExtMod K s 1`
    has vanishing cohomology in all weights `h < s + 1 - p^r`. -/
theorem dp_string_lemma {K : Type*} [Field K] {p s r : ℕ} [CharP K p] (hp : p.Prime)
    (v : Fin s → K) (hv : ∀ a : Fin s, v a ≠ 0)
    (h : ℤ) (hh : h < (s : ℤ) + 1 - (p ^ r : ℤ)) :
    dpStringVanishes p r v h := by
  let w : Fin s → K := fun a => (v a)⁻¹
  have hconj : ∀ x : ExtMod K s 1,
      scaleExt w (dpStringDiff p r v x) =
        dpStringDiff p r (fun _ : Fin s => (1 : K)) (scaleExt w x) := by
    intro x
    rw [dpStringDiff_apply, dpStringDiff_apply, map_add, scaleExt_mulA, scaleExt_mulA,
      scaleExt_eps, scaleExt_iota, scaleAlg_pow, scaleAlg_divPow_eq]
    have hwv : (fun k => w k * v k) = fun _ : Fin s => (1 : K) := by
      ext k; exact inv_mul_cancel₀ (hv k)
    rw [hwv]
  intro x hx_wt hx_cyc
  have hcyc' : dpStringDiff p r (fun _ : Fin s => (1 : K)) (scaleExt w x) = 0 := by
    rw [← hconj x, hx_cyc, map_zero]
  obtain ⟨y', hy'_wt, hy'_eq⟩ :=
    dp_string_lemma_normalized hp h hh (scaleExt w x) (scaleExt_isDPWeight w hx_wt) hcyc'
  refine ⟨scaleExt v y', scaleExt_isDPWeight v hy'_wt, ?_⟩
  have hinv : scaleExt w (scaleExt v y') = y' := by
    rw [scaleExt_comp]
    have hwv : (fun k => w k * v k) = fun _ : Fin s => (1 : K) := by
      ext k; exact inv_mul_cancel₀ (hv k)
    rw [hwv, scaleExt_one]
  have heq : scaleExt w (dpStringDiff p r v (scaleExt v y')) = scaleExt w x := by
    rw [hconj, hinv, hy'_eq]
  exact (scaleExtEquiv (n := 1) v hv).injective heq

end MainTheorem

end AdditiveBases.PrimePower
