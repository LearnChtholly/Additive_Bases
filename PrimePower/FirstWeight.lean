module

/-
  PrimePower/FirstWeight.lean
  Section 6 & Eq. (3) of `Additive_Bases_Complete.pdf`:
  - Nested flag invariants `Bk`, `D_prefix`, `A_coeff`, `E_coeff`, `supportDim`,
    monotonicity and projection inequalities (`Bk_le_term`, `Bk_le_two_mul_D`,
    `Bk_le_prev_add_A`, `Bk_map_eq`, `Bk_le_card_add_Bk_proj`).
  - Zero-shift transfer from `C^{(k)}` to `C_0^{(k+1)}` via `zero_shift_transfer_c`.
  - Proposition 12 (`tower_first_weight.{u}`): cohomology vanishing of `C_{k+1}` below `B_{k+1}`
    and of `C_{k+1}^0` below `B_{k+1} - p^{k+1} N_k`, uniformly for all primes `p` (including `p = 2`).
-/
public import PrimePower.FiberLemma

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases.PrimePower

section Eq3Invariants

/-! ### Eq. (3) nested flag invariants `A_j`, `E_j`, `D_r`, `B_k` -/

/-- Layer weight coefficient `A_j = 2 (p^{j+1} - p^j)` in Eq. (3). -/
def A_coeff (p j : ℕ) : ℤ :=
  2 * ((p ^ (j + 1) : ℤ) - (p ^ j : ℤ))

/-- Exterior correction coefficient `E_0 = 0`, `E_j = p^j - p^{j-1}` (`j ≥ 1`) in Eq. (3). -/
def E_coeff (p j : ℕ) : ℤ :=
  if j = 0 then 0 else (p ^ j : ℤ) - (p ^ (j - 1) : ℤ)

/-- Prefix weighted dimension sum `D_k = ∑_{j=0}^k (p^{j+1} - p^j) N_j`. -/
def D_prefix (p k : ℕ) (N : Fin (k + 1) → ℕ) : ℤ :=
  ∑ j : Fin (k + 1), ((p ^ ((j : ℕ) + 1) : ℤ) - (p ^ (j : ℕ) : ℤ)) * (N j : ℤ)

/-- Support dimension `d(U, S) = dim (U |_S)` of elements of `U` supported inside `S`. -/
def supportDim {K : Type*} [Field K] {m : ℕ}
    (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) : ℕ :=
  Module.finrank K (supportedOn U S)

/-- Inside-bracket term for `S ⊆ Fin m` in Eq. (3). -/
def BkTerm {K : Type*} [Field K] {m : ℕ} (p k : ℕ)
    (U : Fin (k + 1) → Submodule K (Fin m → K)) (S : Finset (Fin m)) : ℤ :=
  (S.card : ℤ) -
    ∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (supportDim (U j) S : ℤ)

/-- Threshold `B_{k+1}` of Eq. (3) for a `(k + 1)`-layer flag `U : Fin (k + 1) → Submodule K (Fin m → K)`. -/
def Bk {K : Type*} [Field K] {m : ℕ} (p k : ℕ)
    (U : Fin (k + 1) → Submodule K (Fin m → K)) : ℤ :=
  (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U j) : ℤ)) +
    (Finset.univ.image (BkTerm p k U)).min' (Finset.univ_nonempty.image _)

lemma A_coeff_nonneg {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : 0 ≤ A_coeff p j := by
  unfold A_coeff
  have hpow : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp (Nat.le_succ j)
  have hpowZ : (p ^ j : ℤ) ≤ (p ^ (j + 1) : ℤ) := by exact_mod_cast hpow
  omega

lemma E_coeff_nonneg {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : 0 ≤ E_coeff p j := by
  unfold E_coeff
  split_ifs with hj
  · exact le_refl 0
  · have hpow : p ^ (j - 1) ≤ p ^ j := Nat.pow_le_pow_right hp (Nat.sub_le j 1)
    have hpowZ : (p ^ (j - 1) : ℤ) ≤ (p ^ j : ℤ) := by exact_mod_cast hpow
    omega

lemma sum_E_coeff (p k : ℕ) :
    ∑ j : Fin (k + 1), E_coeff p (j : ℕ) = (p ^ k : ℤ) - 1 := by
  induction k with
  | zero =>
    simp [E_coeff]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    unfold E_coeff
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma two_mul_D_prefix (p k : ℕ) (N : Fin (k + 1) → ℕ) :
    2 * D_prefix p k N = ∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (N j : ℤ) := by
  unfold D_prefix A_coeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Bk_le_term {K : Type*} [Field K] {m : ℕ} (p k : ℕ)
    (U : Fin (k + 1) → Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    Bk p k U ≤
      (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U j) : ℤ)) +
        BkTerm p k U S := by
  unfold Bk
  exact Int.add_le_add_left
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ S))) _

lemma exists_subset_Bk_eq {K : Type*} [Field K] {m : ℕ} (p k : ℕ)
    (U : Fin (k + 1) → Submodule K (Fin m → K)) :
    ∃ S : Finset (Fin m),
      Bk p k U =
        (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U j) : ℤ)) +
          BkTerm p k U S := by
  have hmem : (Finset.univ.image (BkTerm p k U)).min' (Finset.univ_nonempty.image _) ∈
      Finset.univ.image (BkTerm p k U) :=
    Finset.min'_mem _ _
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨S, _, hS⟩
  exact ⟨S, by unfold Bk; rw [hS]⟩

lemma supportDim_empty {K : Type*} [Field K] {m : ℕ} (U : Submodule K (Fin m → K)) :
    supportDim U (∅ : Finset (Fin m)) = 0 := by
  unfold supportDim
  have hbot : supportedOn U (∅ : Finset (Fin m)) = ⊥ := by
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      ext a
      exact hv.2 a (Finset.notMem_empty a)
    · rintro rfl
      exact ⟨U.zero_mem, fun _ _ => rfl⟩
  rw [hbot, finrank_bot]

lemma Bk_le_two_mul_D {K : Type*} [Field K] {m : ℕ} (p k : ℕ)
    (U : Fin (k + 1) → Submodule K (Fin m → K)) :
    Bk p k U ≤ ∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U j) : ℤ) := by
  have h := Bk_le_term p k U ∅
  have h0 : BkTerm p k U ∅ = 0 := by
    simp [BkTerm, supportDim_empty]
  linarith

lemma Bk_le_prev_add_A {K : Type*} [Field K] {m : ℕ} {p k : ℕ} (hp : 1 ≤ p)
    (U : Fin (k + 2) → Submodule K (Fin m → K)) :
    Bk p (k + 1) U ≤
      Bk p k (fun j => U j.castSucc) +
        A_coeff p (k + 1) * (Module.finrank K (U (Fin.last (k + 1))) : ℤ) := by
  let U_prev : Fin (k + 1) → Submodule K (Fin m → K) := fun j => U j.castSucc
  obtain ⟨S, hS⟩ := exists_subset_Bk_eq p k U_prev
  have hle := Bk_le_term p (k + 1) U S
  have h1 :
      (∑ j : Fin (k + 2), A_coeff p (j : ℕ) * (Module.finrank K (U j) : ℤ)) =
        (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U_prev j) : ℤ)) +
          A_coeff p (k + 1) * (Module.finrank K (U (Fin.last (k + 1))) : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp [U_prev]
  have h2 :
      BkTerm p (k + 1) U S ≤ BkTerm p k U_prev S := by
    unfold BkTerm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hnonneg :
        0 ≤ (A_coeff p (k + 1) + E_coeff p (k + 1)) *
          (supportDim (U (Fin.last (k + 1))) S : ℤ) := by
      have hAE : 0 ≤ A_coeff p (k + 1) + E_coeff p (k + 1) :=
        add_nonneg (A_coeff_nonneg hp (k + 1)) (E_coeff_nonneg hp (k + 1))
      exact mul_nonneg hAE (Nat.cast_nonneg _)
    change _ ≤ _
    linarith
  linarith

lemma Bk_map_eq {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {p k m : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (hli : LinearIndependent K u) :
    Bk p k (layerSpace hN (fun i a => φ (u i a))) = Bk p k (layerSpace hN u) := by
  let u_ext : Fin (N 0) → Fin m → L := fun i a => φ (u i a)
  have hu_ext_li : LinearIndependent L u_ext := by
    have h1 := linearIndependent_rows_map φ (Matrix.of u) hli
    simpa only [Matrix.map_apply, Matrix.of_apply] using h1
  have hdim_eq : ∀ j : Fin (k + 1),
      Module.finrank L (layerSpace hN u_ext j) = Module.finrank K (layerSpace hN u j) := by
    intro j
    rw [layerSpace_finrank hN hu_ext_li j, layerSpace_finrank hN hli j]
  have hsupp_eq : ∀ (j : Fin (k + 1)) (S : Finset (Fin m)),
      supportDim (layerSpace hN u_ext j) S = supportDim (layerSpace hN u j) S := by
    intro j S
    unfold supportDim layerSpace
    have h1 := finrank_supportedOn_rowSpace (Matrix.of (layerPrefix hN u j))
      (layerPrefix_linearIndependent hN hli j) S
    have h2 := finrank_supportedOn_rowSpace (Matrix.of (layerPrefix hN u_ext j))
      (layerPrefix_linearIndependent hN hu_ext_li j) S
    simp only [Matrix.of_apply] at h1 h2
    have hM :
        (Matrix.of fun (i : Fin (N j)) (a : Fin m) =>
          if a ∈ S then (0 : L) else layerPrefix hN u_ext j i a) =
        (Matrix.of fun (i : Fin (N j)) (a : Fin m) =>
          if a ∈ S then (0 : K) else layerPrefix hN u j i a).map φ := by
      ext i a
      simp only [Matrix.of_apply, Matrix.map_apply, layerPrefix, u_ext]
      split_ifs <;> simp
    rw [hM, matrix_rank_map_eq φ] at h2
    omega
  have hterm_eq : ∀ S : Finset (Fin m),
      BkTerm p k (layerSpace hN u_ext) S = BkTerm p k (layerSpace hN u) S := by
    intro S
    unfold BkTerm
    refine congrArg ((S.card : ℤ) - ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [hsupp_eq j S]
  have hsum :
      (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank L (layerSpace hN u_ext j) : ℤ)) =
      (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (layerSpace hN u j) : ℤ)) :=
    Finset.sum_congr rfl fun j _ => by rw [hdim_eq j]
  have himg :
      Finset.univ.image (BkTerm p k (layerSpace hN u_ext)) =
      Finset.univ.image (BkTerm p k (layerSpace hN u)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hterm_eq]
  unfold Bk
  refine congrArg₂ (· + ·) hsum (le_antisymm (Finset.le_min' _ _ _ fun y hy => ?_) (Finset.le_min' _ _ _ fun y hy => ?_))
  · rw [← himg] at hy
    exact Finset.min'_le _ _ hy
  · rw [himg] at hy
    exact Finset.min'_le _ _ hy

lemma supportDim_union_eq {K : Type*} [Field K] {m m' : ℕ}
    (U : Submodule K (Fin m → K))
    (S : Finset (Fin m)) (eI : Fin m' ≃ {a : Fin m // a ∉ S}) (T' : Finset (Fin m')) :
    let T : Finset (Fin m) := S ∪ T'.image (fun j => (eI j).1)
    let U' : Submodule K (Fin m' → K) := Submodule.map (projOut eI) U
    supportDim U T = supportDim U S + supportDim U' T' := by
  intro T U'
  let V := supportedOn U T
  let f : V →ₗ[K] (Fin m' → K) := (projOut eI).domRestrict V
  have hrange : LinearMap.range f = supportedOn U' T' := by
    ext v'
    simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨v, hvU, hvT⟩, rfl⟩
      refine ⟨⟨v, hvU, rfl⟩, fun j hjT' => hvT (eI j).1 fun hm => hjT' ?_⟩
      rcases Finset.mem_union.mp hm with hmS | hmImg
      · exact absurd hmS (eI j).2
      · rw [Finset.mem_image] at hmImg
        rcases hmImg with ⟨j', hj', hjj'⟩
        have hsub : j' = j := eI.injective (Subtype.ext hjj')
        exact hsub ▸ hj'
    · rintro ⟨⟨v, hvU, rfl⟩, hv'T'⟩
      have hvT : v ∈ supportedOn U T := by
        refine ⟨hvU, fun a haT => ?_⟩
        by_cases haS : a ∈ S
        · exact False.elim (haT (Finset.mem_union.mpr (Or.inl haS)))
        · have haT' : eI.symm ⟨a, haS⟩ ∉ T' := by
            intro hm
            apply haT
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, hm, by simp⟩))
          have h0 := hv'T' _ haT'
          simpa [projOut] using h0
      exact ⟨⟨v, hvT⟩, rfl⟩
  have hker : Submodule.map V.subtype (LinearMap.ker f) = supportedOn U S := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w, hwU, _⟩, h0, rfl⟩
      refine ⟨hwU, fun a ha => ?_⟩
      have hja := congrFun h0 (eI.symm ⟨a, ha⟩)
      simpa [projOut] using hja
    · intro ⟨hwU, hwS⟩
      have hwT : v ∈ supportedOn U T := ⟨hwU, fun a haT =>
        hwS a fun haS => haT (Finset.mem_union.mpr (Or.inl haS))⟩
      have h0 : projOut eI v = 0 := by
        ext j
        exact hwS (eI j).1 (eI j).2
      exact ⟨⟨v, hwT⟩, h0, rfl⟩
  have hfin_ker : Module.finrank K (LinearMap.ker f) = supportDim U S := by
    unfold supportDim
    rw [← hker]
    have hdom : LinearMap.range (V.subtype.domRestrict (LinearMap.ker f)) =
        Submodule.map V.subtype (LinearMap.ker f) := by
      ext v
      simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (V.subtype.domRestrict (LinearMap.ker f))
      (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hfin_ker] at hnull
  unfold supportDim at hnull ⊢
  change Module.finrank K (supportedOn U' T') + Module.finrank K (supportedOn U S) =
    Module.finrank K (supportedOn U T) at hnull
  omega

lemma finrank_projOut_add_supportDim {K : Type*} [Field K] {m m' : ℕ}
    (U : Submodule K (Fin m → K))
    (S : Finset (Fin m)) (eI : Fin m' ≃ {a : Fin m // a ∉ S}) :
    Module.finrank K (Submodule.map (projOut eI) U) + supportDim U S = Module.finrank K U := by
  let g : U →ₗ[K] (Fin m' → K) := (projOut eI).domRestrict U
  have hrange : LinearMap.range g = Submodule.map (projOut eI) U := by
    ext v
    simp [g, Submodule.mem_map]
  have hker : Submodule.map U.subtype (LinearMap.ker g) = supportedOn U S := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, g, LinearMap.domRestrict_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w, hwU⟩, h0, rfl⟩
      refine ⟨hwU, fun a ha => ?_⟩
      simpa [projOut] using congrFun h0 (eI.symm ⟨a, ha⟩)
    · intro ⟨hwU, hwS⟩
      refine ⟨⟨v, hwU⟩, ?_, rfl⟩
      ext j
      exact hwS (eI j).1 (eI j).2
  have hfin_ker : Module.finrank K (LinearMap.ker g) = supportDim U S := by
    unfold supportDim
    rw [← hker]
    have hdom : LinearMap.range (U.subtype.domRestrict (LinearMap.ker g)) =
        Submodule.map U.subtype (LinearMap.ker g) := by
      ext v
      simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (U.subtype.domRestrict (LinearMap.ker g))
      (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
  have hnull := LinearMap.finrank_range_add_finrank_ker g
  rwa [hrange, hfin_ker] at hnull

lemma Bk_le_card_add_Bk_proj {K : Type*} [Field K] {p k m m' : ℕ} (hp : 1 ≤ p)
    (U : Fin (k + 1) → Submodule K (Fin m → K)) (hU : Antitone U)
    (S : Finset (Fin m)) (hpos : 1 ≤ supportDim (U (Fin.last k)) S)
    (eI : Fin m' ≃ {a : Fin m // a ∉ S}) :
    let U' : Fin (k + 1) → Submodule K (Fin m' → K) := fun j => Submodule.map (projOut eI) (U j)
    Bk p k U ≤ (S.card : ℤ) + 1 - (p ^ k : ℤ) + Bk p k U' := by
  intro U'
  obtain ⟨T', hT'⟩ := exists_subset_Bk_eq p k U'
  let T : Finset (Fin m) := S ∪ T'.image (fun j => (eI j).1)
  have hBk_T := Bk_le_term p k U T
  have hT_card : (T.card : ℤ) ≤ (S.card : ℤ) + (T'.card : ℤ) := by
    have hc : T.card ≤ S.card + T'.card :=
      (Finset.card_union_le S _).trans (Nat.add_le_add_left Finset.card_image_le S.card)
    exact_mod_cast hc
  have hdim_sub : ∀ j : Fin (k + 1),
      (Module.finrank K (U j) : ℤ) =
        (Module.finrank K (U' j) : ℤ) + (supportDim (U j) S : ℤ) := fun j => by
    exact_mod_cast (finrank_projOut_add_supportDim (U j) S eI).symm
  have hT_supp : ∀ j : Fin (k + 1),
      (supportDim (U j) T : ℤ) = (supportDim (U j) S : ℤ) + (supportDim (U' j) T' : ℤ) :=
    fun j => by exact_mod_cast supportDim_union_eq (U j) S eI T'
  have hpos_j : ∀ j : Fin (k + 1), (1 : ℤ) ≤ (supportDim (U j) S : ℤ) := by
    intro j
    have hle_U : supportedOn (U (Fin.last k)) S ≤ supportedOn (U j) S := by
      intro v ⟨hvU, hvS⟩
      exact ⟨hU (Fin.le_last j) hvU, hvS⟩
    have hle : supportDim (U (Fin.last k)) S ≤ supportDim (U j) S :=
      Submodule.finrank_mono hle_U
    exact_mod_cast hpos.trans hle
  have hE_sum :
      (p ^ k : ℤ) - 1 ≤ ∑ j : Fin (k + 1), E_coeff p (j : ℕ) * (supportDim (U j) S : ℤ) := by
    calc
      (p ^ k : ℤ) - 1 = ∑ j : Fin (k + 1), E_coeff p (j : ℕ) * 1 := by
        simp_rw [mul_one]
        exact (sum_E_coeff p k).symm
      _ ≤ ∑ j : Fin (k + 1), E_coeff p (j : ℕ) * (supportDim (U j) S : ℤ) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hpos_j j) (E_coeff_nonneg hp (j : ℕ))
  have hsum_A :
      ∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U j) : ℤ) =
        (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (Module.finrank K (U' j) : ℤ)) +
          ∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (supportDim (U j) S : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdim_sub j, mul_add]
  have hsum_T :
      ∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (supportDim (U j) T : ℤ) =
        (∑ j : Fin (k + 1), A_coeff p (j : ℕ) * (supportDim (U j) S : ℤ)) +
          (∑ j : Fin (k + 1), E_coeff p (j : ℕ) * (supportDim (U j) S : ℤ)) +
            ∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) *
              (supportDim (U' j) T' : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT_supp j]
    ring
  have hBkU'_eq : BkTerm p k U' T' =
      (T'.card : ℤ) - ∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) *
        (supportDim (U' j) T' : ℤ) := rfl
  have hBkT_eq : BkTerm p k U T =
      (T.card : ℤ) - ∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) *
        (supportDim (U j) T : ℤ) := rfl
  linarith

end Eq3Invariants

section Prop12Helpers

/-! ### Helper lemmas for Proposition 12 (`tower_first_weight`) -/

/-- Root extraction of `p^r`-th power in an algebraically closed field of char `p`. -/
lemma exists_pk_root_algClosed {F : Type*} [Field F] [IsAlgClosed F]
    {p : ℕ} (hp : p.Prime) : ∀ (r : ℕ) (a : F), ∃ β : F, β ^ (p ^ r) = a
  | 0, a => ⟨a, by simp⟩
  | r + 1, a => by
    obtain ⟨γ, hγ⟩ := exists_pk_root_algClosed hp r a
    obtain ⟨β, hβ⟩ := exists_pth_root_algClosed hp γ
    exact ⟨β, by rw [pow_succ', pow_mul, hβ, hγ]⟩

/-- `(∑ i ∈ s, f i) ^ (p^r) = ∑ i ∈ s, (f i) ^ (p^r)` in characteristic `p`. -/
lemma finset_sum_pow_char_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    ∀ r : ℕ, (∑ i ∈ s, f i) ^ (p ^ r) = ∑ i ∈ s, (f i) ^ (p ^ r)
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_mul, finset_sum_pow_char_pow hp s f r, finset_sum_pow_char hp s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_succ]

/-- List-product survival in `TowerMod`: if `L` is a list of elements in `S` and
    `(L.map l).prod • z` IS a boundary while `z` is NOT a boundary, then some intermediate
    cocycle `y` is not a boundary while `l a₀ • y` is a boundary for some `a₀ ∈ S`. -/
lemma exists_tower_step_annihilated {R : Type*} [CommRing R] {m p k : ℕ}
    {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N) (h : ℤ)
    (l : Fin m → R) (z : TowerMod R m (k + 1) N)
    (hz_cyc : IsTCycle p k D h z) (hz_nb : ¬ IsTBoundary p k D h z)
    (S : Finset (Fin m)) (L : List (Fin m)) (hL : ∀ a ∈ L, a ∈ S)
    (hkill : IsTBoundary p k D h ((L.map l).prod • z)) :
    ∃ (a₀ : Fin m) (y : TowerMod R m (k + 1) N),
      a₀ ∈ S ∧ IsTCycle p k D h y ∧ ¬ IsTBoundary p k D h y ∧
      tCohomAnn p k D h z ≤ tCohomAnn p k D h y ∧
      IsTBoundary p k D h (l a₀ • y) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_smul] at hkill
    exact absurd hkill hz_nb
  | cons a t ih =>
    have haS : a ∈ S := hL a (List.mem_cons_self ..)
    have htS : ∀ b ∈ t, b ∈ S := fun b hb => hL b (List.mem_cons_of_mem a hb)
    by_cases htb : IsTBoundary p k D h ((t.map l).prod • z)
    · exact ih htS htb
    · refine ⟨a, (t.map l).prod • z, haS, hz_cyc.smul _, htb, ?_, ?_⟩
      · intro r hr
        rw [mem_tCohomAnn] at hr ⊢
        rw [smul_comm]
        exact hr.smul _
      · simpa only [List.map_cons, List.prod_cons, mul_smul] using hkill

/-- `C_0` vanishing follows from `C` vanishing by dropping all `N (Fin.last k)` variables. -/
lemma tCohomVanishes_C0_of_C {K : Type*} [Field K] {m p k : ℕ} [CharP K p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (B : ℤ)
    (hC : ∀ h < B, TCohomVanishes p k
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N (Fin.last k))) K))) h) :
    ∀ h < B - (p ^ (k + 1) : ℤ) * (N (Fin.last k) : ℤ),
      TCohomVanishes p k (towerDiff p k hN u 0) h := by
  intro h hh
  let n_top := N (Fin.last k)
  let e_cong : MvPolynomial (Fin n_top) K ≃+* MvPolynomial (Fin (n_top + 0)) K :=
    renameRingEquiv K (finCongr (Nat.add_zero n_top).symm)
  have hu_cong : (fun i a => e_cong (MvPolynomial.C (u i a))) =
      fun i a => MvPolynomial.C (u i a) := by
    ext i a; simp [e_cong]
  have hC' : ∀ h' < B, TCohomVanishes p k
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
        (fun i => e_cong (MvPolynomial.X i))) h' := by
    intro h' hh'
    have h1 := (tCohomVanishes_mapTower_equiv_iff e_cong hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a))
      (τ := fun i => (MvPolynomial.X i : MvPolynomial (Fin n_top) K)) (h := h')).mpr (hC h' hh')
    simpa only [hu_cong] using h1
  have hdrop := tower_evalDropHom_vanishing hN hp u n_top 0
    (fun i => e_cong (MvPolynomial.X i)) B hC' h hh
  have hτ0 : (fun i => evalDropHom K n_top 0 (e_cong (MvPolynomial.X i))) =
      fun _ => (0 : MvPolynomial (Fin 0) K) := by
    funext i
    simp only [e_cong, renameRingEquiv_X]
    exact evalDropHom_X_lt K n_top 0 (finCongr (Nat.add_zero n_top).symm i) (by simp)
  rw [hτ0] at hdrop
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have hfinal := (tCohomVanishes_mapTower_equiv_iff e0 hN (p := p) (k := k)
    (u := fun i a => MvPolynomial.C (u i a))
    (τ := fun _ => (0 : MvPolynomial (Fin 0) K)) (h := h)).mpr hdrop
  have hu0 : (fun i a => e0 (MvPolynomial.C (u i a))) = u := by
    ext i a; simp [e0]
  have hτ0' : (fun (_ : Fin n_top) => e0 (0 : MvPolynomial (Fin 0) K)) = 0 := by
    ext i; simp
  rw [hu0, hτ0'] at hfinal
  exact hfinal

private def tExtCardProj {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (c : ℕ) (x : TowerMod R m (k + 1) N) : TowerMod R m (k + 1) N :=
  fun q => if q.2.card = c then x q else 0

private lemma tExtCardProj_isJWeight {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ} {m : ℕ}
    {N : Fin (k + 1) → ℕ} (c : ℕ) {x : TowerMod R m (k + 1) N} (hx : IsJWeight p k J x) :
    IsJWeight p k J (tExtCardProj c x) := by
  intro S I hne
  rw [tExtCardProj]
  split_ifs
  · exact hx S I hne
  · rfl

private lemma towerDiff_zero_tExtCardProj_succ {R : Type*} [CommRing R] {p k m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    (c : ℕ) (x : TowerMod R m (k + 1) N) :
    towerDiff p k hN u 0 (tExtCardProj c x) = tExtCardProj (c + 1) (towerDiff p k hN u 0 x) := by
  ext ⟨S, I⟩
  rw [towerDiff_apply, tExtCardProj, towerDiff_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  by_cases hI : I.card = c + 1
  · rw [ite_eq_left hI, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [TowerMod.mulA_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [TowerMod.eps_apply, TowerMod.eps_apply]
    split_ifs with he
    · have hcard : (I.erase e).card = c := by
        have := Finset.card_erase_add_one he
        omega
      rw [tExtCardProj, ite_eq_left hcard]
    · rfl
  · rw [ite_eq_right hI, Finset.sum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [TowerMod.mulA_apply]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [TowerMod.eps_apply]
    split_ifs with he
    · have hcard : (I.erase e).card ≠ c := by
        have := Finset.card_erase_add_one he
        omega
      rw [tExtCardProj, ite_eq_right hcard, mul_zero, mul_zero]
    · rw [mul_zero]

private lemma towerDiff_zero_card_zero' {R : Type*} [CommRing R] {p k m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    (x : TowerMod R m (k + 1) N) (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N))
    (hI : I.card = 0) :
    towerDiff p k hN u 0 x (S, I) = 0 := by
  rw [towerDiff_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [TowerMod.mulA_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [TowerMod.eps_apply]
  have hI0 : I = ∅ := Finset.card_eq_zero.mp hI
  subst hI0
  simp

/-- Using `zero_shift_transfer_c`, if `C^{(k+1)}` vanishes below `b`, any `D_0^{(k+2)}`-cocycle
    supported at fixed exterior cardinality `c` and `jTowerWeight < b` is a `D_0^{(k+2)}`-boundary
    at the corresponding `towerWeight`. -/
lemma isTBoundary_zero_of_jWeight_and_prev {K : Type*} [Field K] {m p k : ℕ} [CharP K p]
    (hp : p.Prime) {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next)
    (u : Fin (N_next 0) → Fin m → K) (b : ℤ)
    (hvan : ∀ h : ℤ, h < b →
      TCohomVanishes p k
        (towerDiff p k (fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h))
          (fun i a => MvPolynomial.C (restrictFirst u i a)) MvPolynomial.X) h)
    {h_w : ℤ} {c : ℕ} {J : ℤ} (hJb : J < b)
    (hJ_eq : h_w = J + ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) * (c : ℤ))
    {w0 : TowerMod K m (k + 2) N_next}
    (hw0_cyc : IsTCycle p (k + 1) (towerDiff p (k + 1) hN_next u 0) h_w w0)
    (hw0_card : ∀ S I, w0 (S, I) ≠ 0 → I.card = c) :
    IsTBoundary p (k + 1) (towerDiff p (k + 1) hN_next u 0) h_w w0 := by
  have hw0_J : IsJWeight p (k + 1) J w0 := by
    intro S I hne
    by_contra h0
    have hwt := hw0_cyc.1 S I (by
      intro heq
      apply hne
      have hcard := hw0_card S I h0
      rw [towerWeight_eq_jTowerWeight_add, hcard, hJ_eq] at heq
      linarith)
    exact h0 hwt
  obtain ⟨y, hyJ, hDy⟩ := zero_shift_transfer_c hp hN_next u b hvan hJb hw0_J hw0_cyc.2
  cases c with
  | zero =>
    have hw0_zero : w0 = 0 := by
      ext ⟨S, I⟩
      by_cases hI : I.card = 0
      · rw [← hDy, towerDiff_zero_card_zero' hN_next u y S I hI]; rfl
      · by_contra hne
        exact hI (hw0_card S I hne)
    rw [hw0_zero]
    exact IsTBoundary.zero
  | succ c' =>
    let y' := tExtCardProj c' y
    have hy'J : IsJWeight p (k + 1) (J - 2 * (p ^ (k + 1) : ℤ)) y' :=
      tExtCardProj_isJWeight c' hyJ
    have hy'_wt : IsTWeight p (k + 1) (h_w - (p ^ (k + 2) : ℤ)) y' := by
      intro S I hne
      by_contra h0
      have h0y : y (S, I) ≠ 0 := by
        intro hy0
        apply h0
        simp [y', tExtCardProj, hy0]
      have hcard : I.card = c' := by
        by_contra hc
        apply h0
        simp [y', tExtCardProj, hc]
      have hj := hyJ S I (by
        intro heq
        apply hne
        have htw := towerWeight_eq_jTowerWeight_add p (k + 1) S I
        rw [heq, hcard] at htw
        rw [hJ_eq]
        have hc1 : ((c' + 1 : ℕ) : ℤ) = (c' : ℤ) + 1 := by push_cast; ring
        rw [hc1]
        linarith)
      exact h0y hj
    have hDy' : towerDiff p (k + 1) hN_next u 0 y' = w0 := by
      dsimp only [y']
      rw [towerDiff_zero_tExtCardProj_succ, hDy]
      ext ⟨S, I⟩
      rw [tExtCardProj]
      split_ifs with hI
      · rfl
      · symm
        by_contra h0
        exact hI (hw0_card S I h0)
    exact ⟨y', hy'_wt, hDy'⟩

end Prop12Helpers

section Proposition12

set_option maxHeartbeats 400000 in
/-- Core inductive step for Proposition 12 (`tower_first_weight`), uniform in depth `k`. -/
private lemma tower_first_weight_step.{u} {p : ℕ} (hp : p.Prime) (k n_top : ℕ)
    {K : Type u} [Field K] [CharP K p] {m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (hn : N (Fin.last k) = n_top)
    (u : Fin (N 0) → Fin m → K) (hli : LinearIndependent K u)
    (ih_n : ∀ q < n_top, ∀ {L' : Type u} [Field L'] [CharP L' p] {m' : ℕ}
      {N_out : Fin (k + 1) → ℕ} (hN_out : Antitone N_out), N_out (Fin.last k) = q →
      ∀ (u_out : Fin (N_out 0) → Fin m' → L'), LinearIndependent L' u_out →
      ∀ h < Bk p k (layerSpace hN_out u_out) - (p ^ (k + 1) : ℤ) * (N_out (Fin.last k) : ℤ),
        TCohomVanishes p k (towerDiff p k hN_out u_out 0) h)
    (hEmptyContra : ∀ (h₀ g₀ : ℕ) (w0 : TowerMod K m (k + 1) N),
      (h₀ : ℤ) < Bk p k (layerSpace hN u) →
      IsTCycle p k (towerDiff p k hN u 0)
        ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (N (Fin.last k) : ℤ)) w0 →
      ¬ IsTBoundary p k (towerDiff p k hN u 0)
        ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (N (Fin.last k) : ℤ)) w0 →
      (∀ S₀ I₀, w0 (S₀, I₀) ≠ 0 → I₀.card = g₀ + N (Fin.last k)) →
      False) :
    ∀ h : ℤ, h < Bk p k (layerSpace hN u) →
      TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) MvPolynomial.X) h := by
  let n := N (Fin.last k)
  let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))
  have hneg_van : ∀ h : ℤ, h < 0 → TCohomVanishes p k D h := by
    intro h hh x hx
    rw [eq_zero_of_isTWeight_neg hp.two_le hh hx.1]
    exact IsTBoundary.zero
  intro h_target hh_target
  by_contra hnot_van
  have hbad_nonneg : 0 ≤ h_target := by
    by_contra hlt
    push Not at hlt
    exact hnot_van (hneg_van h_target hlt)
  have hex_nat : ∃ h₀ : ℕ, THasNonzeroCohom p k D (h₀ : ℤ) := by
    refine ⟨h_target.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hbad_nonneg]
    exact (not_tCohomVanishes_iff p k D h_target).mp hnot_van
  let h₀ : ℕ := Nat.find hex_nat
  have hh₀_nz : THasNonzeroCohom p k D (h₀ : ℤ) := Nat.find_spec hex_nat
  have hh₀_lt : (h₀ : ℤ) < Bk p k (layerSpace hN u) := by
    have hle : h₀ ≤ h_target.toNat := Nat.find_min' hex_nat (by
      rw [Int.toNat_of_nonneg hbad_nonneg]
      exact (not_tCohomVanishes_iff p k D h_target).mp hnot_van)
    have hleZ : (h₀ : ℤ) ≤ (h_target.toNat : ℤ) := by exact_mod_cast hle
    rw [Int.toNat_of_nonneg hbad_nonneg] at hleZ
    exact lt_of_le_of_lt hleZ hh_target
  have hh₀_min : ∀ h < (h₀ : ℤ), TCohomVanishes p k D h := by
    intro h hh
    by_cases hneg : h < 0
    · exact hneg_van h hneg
    · push Not at hneg
      by_contra hnv
      have hlt_nat : h.toNat < h₀ := by
        have h1 : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hneg
        omega
      exact Nat.find_min hex_nat hlt_nat (by
        rw [Int.toNat_of_nonneg hneg]
        exact (not_tCohomVanishes_iff p k D h).mp hnv)
  let u_top : Fin n → Fin m → K := layerPrefix hN u (Fin.last k)
  have hu_top_li : LinearIndependent K u_top :=
    layerPrefix_linearIndependent hN hli (Fin.last k)
  let U_top := layerSpace hN u (Fin.last k)
  have hdimU_top : Module.finrank K U_top = n := layerSpace_finrank hN hli (Fin.last k)
  let l : Fin m → MvPolynomial (Fin n) K :=
    fun a => ∑ i : Fin n, MvPolynomial.C ((u_top i a) ^ (p ^ (k + 1))) * MvPolynomial.X i
  let killSet : TowerMod (MvPolynomial (Fin n) K) m (k + 1) N → Finset (Fin m) :=
    fun z => Finset.univ.filter fun a => IsTBoundary p k D (h₀ : ℤ) (l a • z)
  let sizes : Finset ℕ := (Finset.range (m + 1)).filter fun s =>
    ∃ z, IsTCycle p k D (h₀ : ℤ) z ∧ ¬ IsTBoundary p k D (h₀ : ℤ) z ∧ (killSet z).card = s
  have hsizes_ne : sizes.Nonempty := by
    rcases hh₀_nz with ⟨z₀, hz₀_cyc, hz₀_nb⟩
    refine ⟨(killSet z₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, z₀, hz₀_cyc, hz₀_nb, rfl⟩⟩
    have hle : (killSet z₀).card ≤ m := (Finset.card_le_univ _).trans (by simp)
    omega
  let kmax : ℕ := sizes.max' hsizes_ne
  have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes hsizes_ne
  obtain ⟨z, hz_cyc, hz_nb, hz_card⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hz_max : ∀ y, IsTCycle p k D (h₀ : ℤ) y → ¬ IsTBoundary p k D (h₀ : ℤ) y →
      (killSet y).card ≤ (killSet z).card := by
    intro y hy_cyc hy_nb
    rw [hz_card]
    refine Finset.le_max' sizes (killSet y).card
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, y, hy_cyc, hy_nb, rfl⟩)
    have hle : (killSet y).card ≤ m := (Finset.card_le_univ _).trans (by simp)
    omega
  let I : Finset (Fin m) := killSet z
  let S : Finset (Fin m) := Finset.univ \ I
  let r : ℕ := supportDim U_top S
  let lVec : Fin m → (Fin n → K) := fun a i => (u_top i a) ^ (p ^ (k + 1))
  let L_span : Submodule K (Fin n → K) := Submodule.span K (lVec '' (I : Set (Fin m)))
  have hdimL : Module.finrank K L_span = n - r := by
    let M_I : Matrix (Fin n) (Fin m) K :=
      Matrix.of fun i a => if a ∈ S then 0 else u_top i a
    have hnull := finrank_supportedOn_rowSpace (Matrix.of u_top) hu_top_li S
    simp only [Matrix.of_apply] at hnull
    have hrank_M_I : M_I.rank = n - r := by
      change supportDim U_top S + M_I.rank = n at hnull
      omega
    have : Fact p.Prime := ⟨hp⟩
    let frob : K →+* K :=
      { toFun := fun x => x ^ (p ^ (k + 1))
        map_one' := one_pow _
        map_mul' := fun x y => mul_pow x y _
        map_zero' := zero_pow (pow_ne_zero _ hp.ne_zero)
        map_add' := fun x y => by
          have hadd := finset_sum_pow_char_pow hp ({0, 1} : Finset ℕ)
            (fun i => if i = 0 then x else y) (k + 1)
          simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hadd }
    have hrank_frob : (M_I.map frob).rank = n - r := by
      rw [matrix_rank_map_eq frob M_I, hrank_M_I]
    have hspan_eq : rowSpace (M_I.map frob)ᵀ = L_span := by
      apply le_antisymm
      · rw [rowSpace, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        change (fun i => frob (M_I i a)) ∈ L_span
        by_cases haS : a ∈ S
        · have h0 : (fun i => frob (M_I i a)) = 0 := by ext i; simp [M_I, haS]
          rw [h0]; exact L_span.zero_mem
        · have haI : a ∈ I := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
            exact not_not.mp haS
          have heq : (fun i => frob (M_I i a)) = lVec a := by ext i; simp [M_I, haS, frob, lVec]
          rw [heq]
          exact Submodule.subset_span ⟨a, haI, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨a, haI, rfl⟩
        have haS : a ∉ S := by
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; exact haI
        have heq : lVec a = (fun i => ((M_I.map frob)ᵀ) a i) := by
          ext i; simp [M_I, haS, frob, lVec]
        rw [heq]
        exact Submodule.subset_span ⟨a, rfl⟩
    rw [← hspan_eq, finrank_rowSpace, Matrix.rank_transpose, hrank_frob]
  have hr_le : r ≤ n := by
    have hle : Module.finrank K (supportedOn U_top S) ≤ Module.finrank K U_top :=
      Submodule.finrank_mono (supportedOn_le U_top S)
    rw [hdimU_top] at hle
    exact hle
  let q : ℕ := n - r
  have hqr : q + r = n := Nat.sub_add_cancel hr_le
  obtain ⟨P, Q, hPQ, hQP, hP_mem, hP_span⟩ := exists_matrix_extending_subspace L_span
  have hP_mem' : ∀ k₀ : Fin n, (k₀ : ℕ) < q → (fun i => P k₀ i) ∈ L_span := by
    intro k₀ hk₀; exact hP_mem k₀ (by rwa [hdimL])
  have hP_span' : ∀ v ∈ L_span, ∃ c : Fin n → K, (∀ k₀ : Fin n, ¬ (k₀ : ℕ) < q → c k₀ = 0) ∧
      v = ∑ k₀ : Fin n, c k₀ • (fun i => P k₀ i) := by
    intro v hv
    obtain ⟨c, hc0, hceq⟩ := hP_span v hv
    exact ⟨c, fun k₀ hk₀ => hc0 k₀ (by rwa [hdimL]), hceq⟩
  let Φ₀ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
    mvPolyLinearEquiv P Q hPQ hQP
  let e_qr : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K :=
    renameRingEquiv K (finCongr hqr.symm)
  let Φ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K := Φ₀.trans e_qr
  let τ_Φ : Fin n → MvPolynomial (Fin (q + r)) K := fun i => Φ (MvPolynomial.X i)
  have hΦ_C : ∀ c : K, Φ (MvPolynomial.C c) = MvPolynomial.C c := by
    intro c; simp [Φ, Φ₀, e_qr]
  have hτ_Φ_homog : ∀ i : Fin n, IsPolyHomog 1 (τ_Φ i) := by
    intro i
    simp only [τ_Φ, Φ, Φ₀, e_qr, RingEquiv.trans_apply, mvPolyLinearEquiv_X,
      map_sum, map_mul, renameRingEquiv_C, renameRingEquiv_X]
    exact isPolyHomog_sum Finset.univ _ fun j _ => isPolyHomog_C_mul_X _ _
  let D_Φ := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ_Φ
  have hu_Φ : (fun i a => Φ (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
    funext i a; exact hΦ_C (u i a)
  let z_Φ : TowerMod (MvPolynomial (Fin (q + r)) K) m (k + 1) N := TowerMod.mapTower Φ.toRingHom z
  have hz_Φ_cyc : IsTCycle p k D_Φ (h₀ : ℤ) z_Φ := by
    have h1 := (isTCycle_mapTower_equiv_iff Φ hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
      (x := z)).mpr hz_cyc
    simpa only [hu_Φ] using h1
  have hz_Φ_nb : ¬ IsTBoundary p k D_Φ (h₀ : ℤ) z_Φ := by
    intro hb
    apply hz_nb
    exact (isTBoundary_mapTower_equiv_iff Φ hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
      (x := z)).mp (by simpa only [hu_Φ] using hb)
  have hvan_Φ : ∀ h' < (h₀ : ℤ), TCohomVanishes p k D_Φ h' := by
    intro h' hh'
    have h1 := (tCohomVanishes_mapTower_equiv_iff Φ hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := h')).mpr (hh₀_min h' hh')
    simpa only [hu_Φ] using h1
  have hbdry_Φ_iff : ∀ f : MvPolynomial (Fin n) K,
      IsTBoundary p k D_Φ (h₀ : ℤ) (Φ f • z_Φ) ↔ IsTBoundary p k D (h₀ : ℤ) (f • z) := by
    intro f
    have h1 := isTBoundary_mapTower_equiv_iff Φ hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
      (x := f • z)
    rw [TowerMod.mapTower_smul] at h1
    have h2 : Φ.toRingHom f = Φ f := rfl
    rw [h2, hu_Φ] at h1
    exact h1
  have hL_span_kill : ∀ v ∈ L_span,
      IsTBoundary p k D (h₀ : ℤ) ((∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i) • z) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, haI, rfl⟩
      exact (Finset.mem_filter.mp haI).2
    · simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_smul]
      exact IsTBoundary.zero
    · intro x y _ _ hx hy
      have hadd : (∑ i : Fin n, MvPolynomial.C ((x + y) i) * MvPolynomial.X i) =
          (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) +
          (∑ i : Fin n, MvPolynomial.C (y i) * MvPolynomial.X i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
      rw [hadd, add_smul]
      exact hx.add hy
    · intro c x _ hx
      have hsmul : (∑ i : Fin n, MvPolynomial.C ((c • x) i) * MvPolynomial.X i) =
          MvPolynomial.C c * (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      rw [hsmul, mul_smul]
      exact hx.smul _
  have hkill_Φ : ∀ k₀ : Fin (q + r), (k₀ : ℕ) < q →
      IsTBoundary p k D_Φ (h₀ : ℤ) ((MvPolynomial.X k₀ : MvPolynomial (Fin (q + r)) K) • z_Φ) := by
    intro k₀ hk₀
    let k₀' : Fin n := finCongr hqr k₀
    have hk₀' : (k₀' : ℕ) < q := hk₀
    have hX_eq : (MvPolynomial.X k₀ : MvPolynomial (Fin (q + r)) K) =
        Φ (∑ i : Fin n, MvPolynomial.C (P k₀' i) * MvPolynomial.X i) := by
      simp only [Φ, RingEquiv.trans_apply, Φ₀, mvPolyLinearEquiv_linForm, e_qr, renameRingEquiv_X]
      congr 1
    rw [hX_eq, hbdry_Φ_iff]
    exact hL_span_kill (fun i => P k₀' i) (hP_mem' k₀' hk₀')
  have hdrop_I_zero : ∀ a ∈ I, evalDropHom K q r (Φ (l a)) = 0 := by
    intro a haI
    have hmem : lVec a ∈ L_span := Submodule.subset_span ⟨a, haI, rfl⟩
    obtain ⟨c, hc0, hceq⟩ := hP_span' (lVec a) hmem
    have hla_eq : l a = ∑ k₀ : Fin n, MvPolynomial.C (c k₀) *
        (∑ i : Fin n, MvPolynomial.C (P k₀ i) * MvPolynomial.X i) := by
      simp only [l, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun hceq i
      simp only [lVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₀ _ => by rw [map_mul, mul_assoc]
    rw [hla_eq, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k₀ _ => ?_
    rw [map_mul, map_mul, hΦ_C, evalDropHom_C]
    by_cases hkq : (k₀ : ℕ) < q
    · have hΦk : Φ (∑ i : Fin n, MvPolynomial.C (P k₀ i) * MvPolynomial.X i) =
          MvPolynomial.X (finCongr hqr.symm k₀) := by
        simp only [Φ, RingEquiv.trans_apply, Φ₀, mvPolyLinearEquiv_linForm, e_qr, renameRingEquiv_X]
      rw [hΦk, evalDropHom_X_lt K q r _ hkq, mul_zero]
    · rw [hc0 k₀ hkq, map_zero, zero_mul]
  by_cases hS_empty : S = ∅
  · have hr0 : r = 0 := by
      change supportDim U_top S = 0
      rw [hS_empty, supportDim_empty]
    have hqn : q = n := by omega
    obtain ⟨g₀, hz'_cyc, hz'_g, hz'_nb, hz'_kill⟩ :=
      exists_gDeg_cycle_of_not_boundary hN u τ_Φ hτ_Φ_homog hz_Φ_cyc hz_Φ_nb
    let z' := tGProj g₀ z_Φ
    have hkill_z' : ∀ k₀ : Fin (q + r), (k₀ : ℕ) < q →
        IsTBoundary p k D_Φ (h₀ : ℤ) ((MvPolynomial.X k₀ : MvPolynomial (Fin (q + r)) K) • z') := by
      intro k₀ hk₀
      exact hz'_kill (MvPolynomial.X k₀) (IsPolyHomog.X k₀) (hkill_Φ k₀ hk₀)
    obtain ⟨w_bar, hw_bar_cyc, hw_bar_g, hw_bar_ann⟩ :=
      tower_evalDropHom_connecting_lift_gDeg hN hp u q r g₀ τ_Φ hτ_Φ_homog (h₀ : ℤ) z'
        hz'_g hvan_Φ hz'_cyc hkill_z'
    have hw_bar_nb : ¬ IsTBoundary p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
          (fun i => evalDropHom K q r (τ_Φ i)))
        ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) w_bar := by
      have h1 := hw_bar_ann 1
      rw [map_one, one_smul, one_smul] at h1
      exact fun hb => hz'_nb (h1.mp hb)
    let e_r0 : MvPolynomial (Fin r) K ≃+* MvPolynomial (Fin 0) K :=
      renameRingEquiv K (finCongr hr0)
    let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
    let e_all : MvPolynomial (Fin r) K ≃+* K := e_r0.trans e0
    let w0_poly : TowerMod (MvPolynomial (Fin 0) K) m (k + 1) N :=
      TowerMod.mapTower e_r0.toRingHom w_bar
    let w0 : TowerMod K m (k + 1) N := TowerMod.mapTower e0.toRingHom w0_poly
    have hw0_g : IsTGDeg (g₀ + n) w0_poly := by
      have h1 := renameRingEquiv_isTGDeg (finCongr hr0) hw_bar_g
      rwa [hqn] at h1
    have hτ_eval0 : (fun i => evalDropHom K q r (τ_Φ i)) = 0 := by
      funext i
      change evalDropHom K q r (τ_Φ i) = 0
      simp only [τ_Φ, Φ, Φ₀, e_qr, RingEquiv.trans_apply, mvPolyLinearEquiv_X,
        map_sum, map_mul, renameRingEquiv_C, renameRingEquiv_X, evalDropHom_C]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ((finCongr hqr.symm j : Fin (q + r)) : ℕ) < q := by simp; omega
      rw [evalDropHom_X_lt K q r _ hj, mul_zero]
    have hu_all : (fun i a => e_all (MvPolynomial.C (u i a))) = u := by
      ext i a; simp [e_all, e_r0, e0]
    have hτ_all : (fun i => e_all (evalDropHom K q r (τ_Φ i))) = 0 := by
      funext i
      change e_all (evalDropHom K q r (τ_Φ i)) = 0
      rw [congrFun hτ_eval0 i]
      simp
    have hw0_eq : TowerMod.mapTower e_all.toRingHom w_bar = w0 := by
      ext q'; rfl
    have hwt_q : (h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ) =
        (h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (n : ℤ) := by rw [hqn]
    have hw0_cyc : IsTCycle p k (towerDiff p k hN u 0)
        ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (n : ℤ)) w0 := by
      have h1 := (isTCycle_mapTower_equiv_iff e_all hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a))
        (τ := fun i => evalDropHom K q r (τ_Φ i))
        (h := (h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) (x := w_bar)).mpr hw_bar_cyc
      rw [hwt_q] at h1
      rwa [hu_all, hτ_all, hw0_eq] at h1
    have hw0_nb : ¬ IsTBoundary p k (towerDiff p k hN u 0)
        ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (n : ℤ)) w0 := by
      intro hb
      have hiff := isTBoundary_mapTower_equiv_iff e_all hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a))
        (τ := fun i => evalDropHom K q r (τ_Φ i))
        (h := (h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) (x := w_bar)
      rw [hu_all, hτ_all, hw0_eq] at hiff
      have hb' : IsTBoundary p k (towerDiff p k hN u 0)
          ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) w0 := by
        rwa [hwt_q]
      exact hw_bar_nb (hiff.mp hb')
    have hw0_card : ∀ S₀ I₀, w0 (S₀, I₀) ≠ 0 → I₀.card = g₀ + n := by
      intro S₀ I₀ hw0_nz
      have hp0_nz : w0_poly (S₀, I₀) ≠ 0 := by
        intro h0
        apply hw0_nz
        simp [w0, TowerMod.mapTower_apply, h0]
      have h0c : (w0_poly (S₀, I₀)).coeff 0 ≠ 0 := by
        intro h0
        apply hp0_nz
        ext d
        have hd0 : d = 0 := Subsingleton.elim d 0
        rw [hd0, h0]
        simp
      have hdeg := hw0_g S₀ I₀ 0 h0c
      simp only [Finsupp.sum_zero_index, mul_zero, add_zero] at hdeg
      exact hdeg
    exact hEmptyContra h₀ g₀ w0 hh₀_lt hw0_cyc hw0_nb hw0_card
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    obtain ⟨w_bar, hw_bar_cyc, hw_bar_ann⟩ :=
      tower_evalDropHom_connecting_lift hN hp u q r τ_Φ (h₀ : ℤ) z_Φ hvan_Φ hz_Φ_cyc hkill_Φ
    let D_bar := towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
      (fun i => evalDropHom K q r (τ_Φ i))
    let f_orig : MvPolynomial (Fin n) K := ∏ a ∈ S, l a
    let f_bar : MvPolynomial (Fin r) K := evalDropHom K q r (Φ f_orig)
    have hf_not_mem : ∀ t : ℕ,
        f_bar ^ t ∉ tCohomAnn p k D_bar ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) w_bar := by
      intro t ht
      rw [mem_tCohomAnn] at ht
      have h1 : f_bar ^ t = evalDropHom K q r (Φ (f_orig ^ t)) := by simp [f_bar]
      rw [h1, hw_bar_ann, hbdry_Φ_iff] at ht
      let L_list : List (Fin m) := (List.replicate t S.toList).flatten
      have hL_mem : ∀ a ∈ L_list, a ∈ S := by
        intro a ha
        simp only [L_list, List.mem_flatten, List.mem_replicate] at ha
        rcases ha with ⟨t', ⟨_, rfl⟩, hat⟩
        exact Finset.mem_toList.mp hat
      have hL_prod : (L_list.map l).prod = f_orig ^ t := by
        simp only [L_list, List.map_flatten, List.prod_flatten, List.map_replicate,
          List.prod_replicate]
        congr 1
        change (S.toList.map l).prod = ∏ a ∈ S, l a
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [← hL_prod] at ht
      obtain ⟨a₀, y, ha₀S, hy_cyc, hy_nb, hy_ann, ha₀_kill⟩ :=
        exists_tower_step_annihilated D (h₀ : ℤ) l z hz_cyc hz_nb S L_list hL_mem ht
      have hsub : I ⊆ killSet y := by
        intro a haI
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ a, hy_ann (Finset.mem_filter.mp haI).2⟩
      have ha₀_not_I : a₀ ∉ I := (Finset.mem_sdiff.mp ha₀S).2
      have ha₀_in_y : a₀ ∈ killSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_kill⟩
      have hssub : I ⊂ killSet y := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => ha₀_not_I (heq ▸ ha₀_in_y)⟩
      have hlt := Finset.card_lt_card hssub
      have hle : (killSet y).card ≤ I.card := hz_max y hy_cyc hy_nb
      omega
    obtain ⟨P_id, hP_prime, hAnn_le, hf_notP⟩ :=
      exists_prime_of_pow_not_mem
        (tCohomAnn p k D_bar ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) w_bar)
        f_bar hf_not_mem
    have : P_id.IsPrime := hP_prime
    let _ : CharP (MvPolynomial (Fin r) K) p := mvPoly_charP
    have hres_nz := tower_prime_fiber hp hN
      (fun i a => MvPolynomial.C (u i a)) (fun i => evalDropHom K q r (τ_Φ i))
      ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) w_bar hw_bar_cyc P_id hAnn_le
    let L_res := IsLocalRing.ResidueField (Localization.AtPrime P_id)
    let ψ_res : MvPolynomial (Fin r) K →+* L_res :=
      (IsLocalRing.residue (Localization.AtPrime P_id)).comp
        (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P_id))
    let L' : Type u := AlgebraicClosure L_res
    let ι_alg : L_res →+* L' := algebraMap L_res L'
    let ψ_r : MvPolynomial (Fin r) K →+* L' := ι_alg.comp ψ_res
    let ψ_full : MvPolynomial (Fin n) K →+* L' :=
      ψ_r.comp ((evalDropHom K q r).comp Φ.toRingHom)
    let φ_K : K →+* L' := ψ_full.comp MvPolynomial.C
    let u_ext : Fin (N 0) → Fin m → L' := fun i a => φ_K (u i a)
    let lam : Fin n → L' := fun i => ψ_full (MvPolynomial.X i)
    let _ : CharP L' p :=
      ⟨fun k₀ => by
        rw [← map_natCast φ_K, map_eq_zero_iff φ_K φ_K.injective, CharP.cast_eq_zero_iff K p k₀]⟩
    have hL'_nz : THasNonzeroCohom p k (towerDiff p k hN u_ext lam)
        ((h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ)) := by
      have h1 := tHasNonzeroCohom_field_ext ι_alg hN hres_nz
      have hu_eq : (fun i a => ι_alg (ψ_res (MvPolynomial.C (u i a)))) = u_ext := by
        ext i a
        simp only [u_ext, φ_K, ψ_full, ψ_r, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, hΦ_C, evalDropHom_C]
      have hτ_eq : (fun i => ι_alg (ψ_res (evalDropHom K q r (τ_Φ i)))) = lam := by
        ext i; rfl
      rwa [hu_eq, hτ_eq] at h1
    have hψ_I : ∀ a ∈ I, ψ_full (l a) = 0 := by
      intro a haI
      simp only [ψ_full, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        hdrop_I_zero a haI, map_zero]
    have hψ_f_ne : ψ_full f_orig ≠ 0 := by
      change ι_alg (ψ_res f_bar) ≠ 0
      intro h0
      have hres0 : ψ_res f_bar = 0 := ι_alg.injective (by rwa [map_zero])
      have hmem_max : algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P_id) f_bar ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P_id) :=
        (IsLocalRing.residue_eq_zero_iff _).mp hres0
      have hnot_unit : ¬ IsUnit (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P_id) f_bar) :=
        (IsLocalRing.mem_maximalIdeal _).mp hmem_max
      exact hnot_unit (IsLocalization.map_units (Localization.AtPrime P_id)
        (⟨f_bar, hf_notP⟩ : P_id.primeCompl))
    have hψ_S : ∀ a ∈ S, ψ_full (l a) ≠ 0 := by
      intro a haS h0
      apply hψ_f_ne
      simp only [f_orig, map_prod]
      exact Finset.prod_eq_zero haS h0
    have hroot : ∀ i : Fin n, ∃ β : L', β ^ (p ^ (k + 1)) = lam i :=
      fun i => exists_pk_root_algClosed hp (k + 1) (lam i)
    let β : Fin n → L' := fun i => Classical.choose (hroot i)
    have hβ_pow : ∀ i : Fin n, (β i) ^ (p ^ (k + 1)) = lam i :=
      fun i => Classical.choose_spec (hroot i)
    let u_ext_top : Fin n → Fin m → L' := layerPrefix hN u_ext (Fin.last k)
    let L_vec : Fin m → L' := fun a => ∑ i : Fin n, β i * u_ext_top i a
    have hL_pow : ∀ a : Fin m, (L_vec a) ^ (p ^ (k + 1)) = ψ_full (l a) := by
      intro a
      rw [show L_vec a = ∑ i : Fin n, β i * u_ext_top i a from rfl,
        finset_sum_pow_char_pow hp Finset.univ _ (k + 1)]
      simp only [l, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, hβ_pow i, mul_comm]
      rfl
    have hS_eq : S = vecSupp L_vec := by
      ext a
      simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro haS h0
        apply hψ_S a haS
        rw [← hL_pow a, h0, zero_pow (pow_ne_zero _ hp.ne_zero)]
      · intro hne
        by_contra haS
        have haI : a ∈ I := by
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
          exact not_not.mp haS
        have hpow0 : (L_vec a) ^ (p ^ (k + 1)) = 0 := by rw [hL_pow a, hψ_I a haI]
        exact hne (eq_zero_of_pow_eq_zero hpow0)
    have hβ_ne : ∃ i : Fin n, β i ≠ 0 := by
      rcases hS_ne with ⟨a, haS⟩
      rw [hS_eq, vecSupp, Finset.mem_filter] at haS
      by_contra hall
      push Not at hall
      apply haS.2
      simp [L_vec, hall]
    have hu_ext_li : LinearIndependent L' u_ext := by
      have h1 := linearIndependent_rows_map φ_K (Matrix.of u) hli
      simpa only [Matrix.map_apply, Matrix.of_apply] using h1
    have hr_ext : r = supportDim (layerSpace hN u_ext (Fin.last k)) S := by
      have hu_ext_top_li : LinearIndependent L' u_ext_top :=
        layerPrefix_linearIndependent hN hu_ext_li (Fin.last k)
      have h1 := finrank_supportedOn_rowSpace (Matrix.of u_top) hu_top_li S
      have h2 := finrank_supportedOn_rowSpace (Matrix.of u_ext_top) hu_ext_top_li S
      simp only [Matrix.of_apply] at h1 h2
      have hM_eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : L') else u_ext_top i a) =
          (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K) else u_top i a).map φ_K := by
        ext i a
        simp only [Matrix.of_apply, Matrix.map_apply, u_ext_top, u_top, layerPrefix, u_ext]
        split_ifs <;> simp
      rw [hM_eq, matrix_rank_map_eq] at h2
      change supportDim U_top S + _ = n at h1
      change supportDim (layerSpace hN u_ext (Fin.last k)) S + _ = n at h2
      omega
    have hr_pos : 1 ≤ r := by
      have hL_mem : L_vec ∈ supportedOn (layerSpace hN u_ext (Fin.last k)) S := by
        refine ⟨?_, fun a haS => ?_⟩
        · have hlin : L_vec = ∑ i : Fin n, β i • u_ext_top i := by
            ext a; simp [L_vec]
          rw [hlin]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · by_contra hne
          exact haS (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
      have hL_ne0 : L_vec ≠ 0 := by
        rcases hS_ne with ⟨a, haS⟩
        rw [hS_eq, vecSupp, Finset.mem_filter] at haS
        intro h0; exact haS.2 (congrFun h0 a)
      have hne_bot : supportedOn (layerSpace hN u_ext (Fin.last k)) S ≠ ⊥ := by
        intro hbot; rw [hbot, Submodule.mem_bot] at hL_mem; exact hL_ne0 hL_mem
      have hne0 : Module.finrank L' (supportedOn (layerSpace hN u_ext (Fin.last k)) S) ≠ 0 :=
        fun hz => hne_bot (Submodule.finrank_eq_zero.mp hz)
      rw [hr_ext]
      exact Nat.pos_of_ne_zero (by simpa [supportDim] using hne0)
    let m' : ℕ := Fintype.card {a : Fin m // a ∉ S}
    let eI : Fin m' ≃ {a : Fin m // a ∉ S} := (Fintype.equivFin {a : Fin m // a ∉ S}).symm
    let U' : Fin (k + 1) → Submodule L' (Fin m' → L') :=
      fun j => Submodule.map (projOut eI) (layerSpace hN u_ext j)
    let b' : ℤ := Bk p k U' - (p ^ (k + 1) : ℤ) * (q : ℤ)
    have hC0_out : ∀ {N_out : Fin (k + 1) → ℕ} (hN_out : Antitone N_out)
        (u_out : Fin (N_out 0) → Fin m' → L'),
        LinearIndependent L' u_out →
        (∀ j : Fin (k + 1), rowSpace (Matrix.of (layerPrefix hN_out u_out j)) = U' j) →
        ∀ h < b', TCohomVanishes p k (towerDiff p k hN_out u_out 0) h := by
      intro N_out hN_out u_out hu_out_li hu_out_span
      have hlayer_eq : layerSpace hN_out u_out = U' := funext hu_out_span
      have hN_out_eq : N_out (Fin.last k) = q := by
        have hfin1 := layerSpace_finrank hN_out hu_out_li (Fin.last k)
        have hfin2 := finrank_projOut_add_supportDim (layerSpace hN u_ext (Fin.last k)) S eI
        have hdim_ext : Module.finrank L' (layerSpace hN u_ext (Fin.last k)) = n :=
          layerSpace_finrank hN hu_ext_li (Fin.last k)
        change Module.finrank L' (layerSpace hN_out u_out (Fin.last k)) = N_out (Fin.last k) at hfin1
        change Module.finrank L' (U' (Fin.last k)) +
          supportDim (layerSpace hN u_ext (Fin.last k)) S = _ at hfin2
        rw [hlayer_eq] at hfin1
        rw [← hr_ext, hdim_ext] at hfin2
        omega
      have hq_lt : q < n_top := by omega
      have hIH := ih_n q hq_lt hN_out hN_out_eq u_out hu_out_li
      intro h hh
      exact hIH h (by rw [hlayer_eq, hN_out_eq]; exact hh)
    have hFib := nonzero_fiber_reduction hp hN u_ext hu_ext_li β hβ_ne S hS_eq eI b' hC0_out
    have hlam_eq : (fun i => (β i) ^ (p ^ (k + 1))) = lam := funext hβ_pow
    rw [hlam_eq] at hFib
    have hge : (S.card : ℤ) + 1 - (p ^ k : ℤ) + b' ≤ (h₀ : ℤ) - (p ^ (k + 1) : ℤ) * (q : ℤ) := by
      by_contra hlt
      push Not at hlt
      exact (not_tCohomVanishes_iff p k _ _).mpr hL'_nz (hFib _ hlt)
    have hBk_ext : Bk p k (layerSpace hN u_ext) = Bk p k (layerSpace hN u) :=
      Bk_map_eq φ_K hN u hli
    have hBk_proj := Bk_le_card_add_Bk_proj hp.one_le (layerSpace hN u_ext)
      (fun _ _ h => layerSpace_antitone hN u_ext h) S (by omega) eI
    have hBk_proj' : Bk p k (layerSpace hN u) ≤
        (S.card : ℤ) + 1 - (p ^ k : ℤ) + Bk p k U' := by
      rw [← hBk_ext]
      exact hBk_proj
    dsimp only [b'] at hge
    linarith

/-- **Proposition 12 (`prop:first-weight`, Eq. (3)):**
    For every prime `p` (including `p = 2`), every tower depth `k`, every field `K` of characteristic `p`,
    and every linearly independent tuple `u` spanning an antitone nested flag `U_0 ⊇ ... ⊇ U_k`:
    1. `H^h(C_{k+1}) = 0` for all `h < B_{k+1}(U)`;
    2. `H^h(C_{k+1}^0) = 0` for all `h < B_{k+1}(U) - p^{k+1} N_k`. -/
theorem tower_first_weight.{u} {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (n_top : ℕ) {K : Type u} [Field K] [CharP K p] {m : ℕ}
      {N : Fin (k + 1) → ℕ} (hN : Antitone N), N (Fin.last k) = n_top →
      ∀ (u : Fin (N 0) → Fin m → K), LinearIndependent K u →
      (∀ h : ℤ, h < Bk p k (layerSpace hN u) →
        TCohomVanishes p k
          (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) MvPolynomial.X) h) ∧
      (∀ h : ℤ, h < Bk p k (layerSpace hN u) - (p ^ (k + 1) : ℤ) * (N (Fin.last k) : ℤ) →
        TCohomVanishes p k (towerDiff p k hN u 0) h) := by
  intro k
  induction k with
  | zero =>
    intro n_top
    induction n_top using Nat.strong_induction_on with
    | ind n_top ih_n =>
      intro K _ _ m N hN hn u hli
      have hPart1 : ∀ h : ℤ, h < Bk p 0 (layerSpace hN u) →
          TCohomVanishes p 0
            (towerDiff p 0 hN (fun i a => MvPolynomial.C (u i a)) MvPolynomial.X) h := by
        refine tower_first_weight_step hp 0 n_top hN hn u hli
          (fun q hq {_L'} _ _ {_m'} {_N_out} hN_out hN_out_eq u_out hu_out_li =>
            (ih_n q hq hN_out hN_out_eq u_out hu_out_li).2) ?_
        intro h₀ g₀ w0 hh₀_lt hw0_cyc hw0_nb hw0_card
        have hw0_ne : w0 ≠ 0 := fun h0 => hw0_nb (h0 ▸ IsTBoundary.zero)
        have hex_nz : ∃ S₀ I₀, w0 (S₀, I₀) ≠ 0 := by
          by_contra hall; push Not at hall; apply hw0_ne; ext ⟨S₀, I₀⟩; exact hall S₀ I₀
        rcases hex_nz with ⟨S₀, I₀, hw0_nz⟩
        have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
        have hwt_eq : towerWeight p 0 S₀ I₀ = (h₀ : ℤ) - (p ^ 1 : ℤ) * (N 0 : ℤ) := by
          by_contra hne; exact hw0_nz (hw0_cyc.1 S₀ I₀ hne)
        have hcard_eq : I₀.card = g₀ + N 0 := by
          rw [← hlast0]; exact hw0_card S₀ I₀ hw0_nz
        have hj_eq := towerWeight_eq_jTowerWeight_add p 0 S₀ I₀
        have hj_val : jTowerWeight p 0 S₀ I₀ =
            (h₀ : ℤ) - A_coeff p 0 * (N 0 : ℤ) - ((p : ℤ) - 2) * (g₀ : ℤ) := by
          have hA : A_coeff p 0 = 2 * ((p : ℤ) - 1) := by simp [A_coeff]
          rw [hwt_eq, hcard_eq] at hj_eq
          push_cast at hj_eq
          have hring :
              (h₀ : ℤ) - (p : ℤ) ^ 1 * (N 0 : ℤ) -
                ((p : ℤ) ^ 1 - 2 * (p : ℤ) ^ 0) * ((g₀ : ℤ) + (N 0 : ℤ)) =
              (h₀ : ℤ) - A_coeff p 0 * (N 0 : ℤ) - ((p : ℤ) - 2) * (g₀ : ℤ) := by
            rw [hA]; simp only [pow_one, pow_zero]; ring
          linarith
        have hj_nonneg : 0 ≤ jTowerWeight p 0 S₀ I₀ := by
          unfold jTowerWeight
          have hsum0 : ∑ e ∈ I₀, (2 * (p ^ 0 : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) = 0 :=
            Finset.sum_eq_zero fun e _ => by
              have he0 : e.1 = 0 := Fin.eq_zero e.1
              simp [he0]
          rw [hsum0, add_zero]
          positivity
        have hBk_top := Bk_le_two_mul_D p 0 (layerSpace hN u)
        rw [Fin.sum_univ_one] at hBk_top
        simp only [Fin.val_zero, Fin.isValue] at hBk_top
        have hdim0 : Module.finrank K (layerSpace hN u 0) = N 0 := by
          rw [← hlast0]
          exact layerSpace_finrank hN hli (Fin.last 0)
        rw [hdim0] at hBk_top
        have hp2 : 0 ≤ ((p : ℤ) - 2) * (g₀ : ℤ) := by
          have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
          exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
        linarith
      exact ⟨hPart1, tCohomVanishes_C0_of_C hp hN u (Bk p 0 (layerSpace hN u)) hPart1⟩
  | succ k ih_k =>
    intro n_top
    induction n_top using Nat.strong_induction_on with
    | ind n_top ih_n =>
      intro K _ _ m N hN hn u hli
      have hPart1 : ∀ h : ℤ, h < Bk p (k + 1) (layerSpace hN u) →
          TCohomVanishes p (k + 1)
            (towerDiff p (k + 1) hN (fun i a => MvPolynomial.C (u i a)) MvPolynomial.X) h := by
        refine tower_first_weight_step hp (k + 1) n_top hN hn u hli
          (fun q hq {_L'} _ _ {_m'} {_N_out} hN_out hN_out_eq u_out hu_out_li =>
            (ih_n q hq hN_out hN_out_eq u_out hu_out_li).2) ?_
        intro h₀ g₀ w0 hh₀_lt hw0_cyc hw0_nb hw0_card
        let N_prev : Fin (k + 1) → ℕ := fun j => N j.castSucc
        have hN_prev : Antitone N_prev := fun _ _ h => hN (Fin.castSucc_le_castSucc_iff.mpr h)
        have hvan_prev : ∀ h' < Bk p k (layerSpace hN_prev (restrictFirst u)),
            TCohomVanishes p k
              (towerDiff p k hN_prev (fun i a => MvPolynomial.C (restrictFirst u i a)) MvPolynomial.X) h' :=
          (ih_k (N_prev (Fin.last k)) hN_prev rfl (restrictFirst u) hli).1
        let J : ℤ := (h₀ : ℤ) - (p ^ (k + 2) : ℤ) * (N (Fin.last (k + 1)) : ℤ) -
          ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) * ((g₀ + N (Fin.last (k + 1)) : ℕ) : ℤ)
        have hJ_eq : (h₀ : ℤ) - (p ^ (k + 2) : ℤ) * (N (Fin.last (k + 1)) : ℤ) =
            J + ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) * ((g₀ + N (Fin.last (k + 1)) : ℕ) : ℤ) := by
          ring
        have hBk_prev := Bk_le_prev_add_A hp.one_le (layerSpace hN u)
        have hlayer_prev : (fun j : Fin (k + 1) => layerSpace hN u j.castSucc) =
            layerSpace hN_prev (restrictFirst u) := by
          ext j v; rfl
        have hdim_last : Module.finrank K (layerSpace hN u (Fin.last (k + 1))) = N (Fin.last (k + 1)) :=
          layerSpace_finrank hN hli (Fin.last (k + 1))
        rw [hlayer_prev, hdim_last] at hBk_prev
        have hp_pow_pos : (0 : ℤ) ≤ (p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ) := by
          have h1 : (p ^ (k + 2) : ℤ) = (p : ℤ) * (p ^ (k + 1) : ℤ) := by rw [pow_succ']
          have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
          have h3 : (0 : ℤ) ≤ (p ^ (k + 1) : ℤ) := by positivity
          nlinarith
        have hJ_lt : J < Bk p k (layerSpace hN_prev (restrictFirst u)) := by
          have hA : A_coeff p (k + 1) = 2 * ((p ^ (k + 2) : ℤ) - (p ^ (k + 1) : ℤ)) := rfl
          have hg_nn : (0 : ℤ) ≤ (g₀ : ℤ) := Nat.cast_nonneg g₀
          have hmul_nn : 0 ≤ ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) * (g₀ : ℤ) :=
            mul_nonneg hp_pow_pos hg_nn
          have hring :
              (h₀ : ℤ) - (p ^ (k + 2) : ℤ) * (N (Fin.last (k + 1)) : ℤ) -
                ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) *
                  ((g₀ : ℤ) + (N (Fin.last (k + 1)) : ℤ)) =
              (h₀ : ℤ) - A_coeff p (k + 1) * (N (Fin.last (k + 1)) : ℤ) -
                ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) * (g₀ : ℤ) := by
            rw [hA]; ring
          dsimp only [J]
          push_cast
          linarith
        exact hw0_nb (isTBoundary_zero_of_jWeight_and_prev hp hN u _ hvan_prev hJ_lt hJ_eq
          hw0_cyc hw0_card)
      exact ⟨hPart1, tCohomVanishes_C0_of_C hp hN u (Bk p (k + 1) (layerSpace hN u)) hPart1⟩

end Proposition12

end AdditiveBases.PrimePower
