module

/-
  PrimePower/FiberReduction.lean
  Formalization of Section 3 (Nonzero Fiber Reduction & Universal Conjugation)
  of `Additive_Bases_All_Prime_Powers.tex`:
  - Lemma `lem:adapted` (`exists_adapted_nested_basis`)
  - Elementary tower conjugations (`towerTransvOp`, `towerDiagOp`, `towerIotaIotaOp`, `towerEpsIotaOp`)
  - Universal polynomial-to-tower divided-power lemmas
  - Lemma `lem:conj` (`universal_fiber_conjugation`)
  - Lemma `lem:fiber` (`nonzero_fiber_reduction`)
-/
public import PrimePower.Tower
public import PrimePower.StringLemma
public import AdditiveBases.Fiber
public import AdditiveBases.FirstWeight

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace AdditiveBases.PrimePower

/-! ### Section 1: Nested adapted basis (Lemma `lem:adapted`) -/

section AdaptedBasis

variable {L' : Type*} [Field L']

/-- Coordinate projection `(Fin m → L') →ₗ[L'] (Fin m' → L')` onto `Fin m \ S`. -/
def projOut {m m' : ℕ} {S : Finset (Fin m)} (eI : Fin m' ≃ {a : Fin m // a ∉ S}) :
    (Fin m → L') →ₗ[L'] (Fin m' → L') where
  toFun v j := v (eI j).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma projOut_apply {m m' : ℕ} {S : Finset (Fin m)} (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v : Fin m → L') (j : Fin m') :
    projOut eI v j = v (eI j).1 := rfl

lemma mem_supportedOn_iff_projOut {m m' : ℕ} {S : Finset (Fin m)}
    (eI : Fin m' ≃ {a : Fin m // a ∉ S}) (U : Submodule L' (Fin m → L')) (v : Fin m → L') :
    v ∈ supportedOn U S ↔ v ∈ U ∧ projOut eI v = 0 := by
  constructor
  · intro ⟨hvU, hvS⟩
    refine ⟨hvU, ?_⟩
    ext j
    exact hvS (eI j).1 (eI j).2
  · rintro ⟨hvU, hproj⟩
    refine ⟨hvU, fun a ha => ?_⟩
    let j := eI.symm ⟨a, ha⟩
    have hj : (eI j).1 = a := congrArg Subtype.val (eI.apply_symm_apply ⟨a, ha⟩)
    rw [← hj]
    exact congrFun hproj j

/-- Helper: split a sum over `Fin n` at `a ≤ n` into a prefix sum over `Fin a` and suffix sum. -/
lemma sum_fin_split {M : Type*} [AddCommMonoid M] {a n : ℕ} (han : a ≤ n) (f : Fin n → M) :
    (∑ j : Fin n, f j) =
      (∑ i : Fin a, f ⟨i.1, Nat.lt_of_lt_of_le i.2 han⟩) +
      (∑ l : Fin (n - a), f ⟨a + l.1, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => (j : ℕ) < a)]
  refine congrArg₂ (· + ·) ?_ ?_
  · symm
    refine Finset.sum_nbij (fun i : Fin a => (⟨i.1, Nat.lt_of_lt_of_le i.2 han⟩ : Fin n))
      (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · symm
    refine Finset.sum_nbij (fun l : Fin (n - a) => (⟨a + l.1, by omega⟩ : Fin n))
      (fun l _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩))
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj => ⟨⟨j.1 - a, by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2; omega⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _),
        Fin.ext (by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2; dsimp; omega)⟩)
      (fun _ _ => rfl)

/-- Helper: extract a finite tuple basis from a finite-dimensional submodule `C`. -/
lemma exists_basis_tuple {V : Type*} [AddCommGroup V] [Module L' V] [Module.Finite L' V]
    (C : Submodule L' V) {d : ℕ} (hd : Module.finrank L' C = d) :
    ∃ (b : Fin d → V),
      (∀ i : Fin d, b i ∈ C) ∧
      LinearIndependent L' b ∧
      Submodule.span L' (Set.range b) = C := by
  let b0 := Module.Basis.ofVectorSpace L' C
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex L' C) := Module.Finite.finite_basis b0
  let : Fintype (Module.Basis.ofVectorSpaceIndex L' C) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex L' C) = d := by
    rw [← Module.finrank_eq_card_basis b0, hd]
  let bC : Module.Basis (Fin d) L' C := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let b : Fin d → V := fun i => (bC i : V)
  have hb_mem : ∀ i, b i ∈ C := fun i => (bC i).2
  have hb_li : LinearIndependent L' b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp bC.linearIndependent c ?_
    apply Subtype.ext
    simpa [b] using hc
  have hb_span : Submodule.span L' (Set.range b) = C := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb_mem i)
    · rw [finrank_span_eq_card hb_li, Fintype.card_fin, hd]
  exact ⟨b, hb_mem, hb_li, hb_span⟩

/-- Extend any linearly independent basis `wA : Fin dA → V` of a subspace `A ≤ B`
    to a linearly independent basis `wB : Fin dB → V` of `B` matching `wA` on `[0, dA)`. -/
lemma extend_basis_submodule {V : Type*} [AddCommGroup V] [Module L' V] [Module.Finite L' V]
    {A B : Submodule L' V} (hAB : A ≤ B)
    {dA dB : ℕ} (hdA : Module.finrank L' A = dA) (hdB : Module.finrank L' B = dB)
    (wA : Fin dA → V) (hwA_li : LinearIndependent L' wA)
    (hwA_span : Submodule.span L' (Set.range wA) = A) :
    ∃ (hd_le : dA ≤ dB) (wB : Fin dB → V),
      LinearIndependent L' wB ∧
      Submodule.span L' (Set.range wB) = B ∧
      (∀ j : Fin dA, wB ⟨j.1, Nat.lt_of_lt_of_le j.2 hd_le⟩ = wA j) := by
  have hd_le : dA ≤ dB := by
    rw [← hdA, ← hdB]
    exact Submodule.finrank_mono hAB
  let A_in_B : Submodule L' B := Submodule.comap B.subtype A
  have hA_in_B_finrank : Module.finrank L' A_in_B = dA := by
    let φ : A_in_B →ₗ[L'] A :=
      { toFun := fun x => ⟨(x : B).1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : V)) h))
    have hsurj : Function.Surjective φ := fun ⟨v, hvA⟩ => ⟨⟨⟨v, hAB hvA⟩, hvA⟩, rfl⟩
    let e : A_in_B ≃ₗ[L'] A := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
    rw [e.finrank_eq, hdA]
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl A_in_B
  have hC_dim : Module.finrank L' C = dB - dA := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hA_in_B_finrank, hdB] at hsum
    omega
  obtain ⟨bC_raw, hbC_mem, hbC_li, hbC_span⟩ := exists_basis_tuple (L' := L') C hC_dim
  let bC : Fin (dB - dA) → V := fun l => ((bC_raw l : B) : V)
  let wB : Fin dB → V := fun j =>
    if hj : (j : ℕ) < dA then wA ⟨j, hj⟩ else bC ⟨(j : ℕ) - dA, by omega⟩
  have hwB_B : ∀ j : Fin dB, wB j ∈ B := by
    intro j; dsimp only [wB]; split_ifs
    · exact hAB (hwA_span ▸ Submodule.subset_span ⟨_, rfl⟩)
    · exact (bC_raw _).2
  have hwB_li : LinearIndependent L' wB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ j : Fin dB, c j • wB j =
        (∑ i : Fin dA, c ⟨i.1, Nat.lt_of_lt_of_le i.2 hd_le⟩ • wA i) +
        (∑ l : Fin (dB - dA), c ⟨dA + l.1, by omega⟩ • bC l) := by
      rw [sum_fin_split hd_le (fun j => c j • wB j)]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by simp [wB, i.2])
        (Finset.sum_congr rfl fun l _ => by
          have hnot : ¬(dA + l.1 < dA) := by omega
          simp only [wB, dite_eq_right hnot]
          congr 2; ext; dsimp; omega)
    rw [hsplit] at hc
    have hxA_mem : (∑ i : Fin dA, c ⟨i.1, Nat.lt_of_lt_of_le i.2 hd_le⟩ • wA i) ∈ A := by
      refine Submodule.sum_mem A fun i _ => Submodule.smul_mem A _ ?_
      rw [← hwA_span]; exact Submodule.subset_span ⟨i, rfl⟩
    let xA_B : B := ⟨∑ i : Fin dA, c ⟨i.1, Nat.lt_of_lt_of_le i.2 hd_le⟩ • wA i, hAB hxA_mem⟩
    let xC_B : B := ∑ l : Fin (dB - dA), c ⟨dA + l.1, by omega⟩ • bC_raw l
    have hxC_mem : xC_B ∈ C := Submodule.sum_mem C fun l _ => Submodule.smul_mem C _ (hbC_mem l)
    have hadd0 : xA_B + xC_B = 0 := Subtype.ext (by
      simpa [xA_B, xC_B, bC, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hc)
    have hneg : xA_B = -xC_B := eq_neg_of_add_eq_zero_left hadd0
    have hboth : xA_B ∈ A_in_B ⊓ C := ⟨hxA_mem, hneg ▸ C.neg_mem hxC_mem⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
    have hcA : ∀ i : Fin dA, c ⟨i.1, Nat.lt_of_lt_of_le i.2 hd_le⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hwA_li _ (congrArg Subtype.val hboth)
    have hxC0 : xC_B = 0 := by rw [← neg_eq_zero, ← hneg, hboth]
    have hcC : ∀ l : Fin (dB - dA), c ⟨dA + l.1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hbC_li _ hxC0
    intro j
    by_cases hj : (j : ℕ) < dA
    · have : j = ⟨(⟨j, hj⟩ : Fin dA).1, Nat.lt_of_lt_of_le hj hd_le⟩ := Fin.ext rfl
      rw [this]; exact hcA ⟨j, hj⟩
    · have : j = ⟨dA + (⟨j.1 - dA, by omega⟩ : Fin (dB - dA)).1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [this]; exact hcC ⟨j.1 - dA, by omega⟩
  have hwB_span : Submodule.span L' (Set.range wB) = B := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hwB_B j)
    · rw [finrank_span_eq_card hwB_li, Fintype.card_fin, hdB]
  exact ⟨hd_le, wB, hwB_li, hwB_span, fun j => by simp [wB, j.2]⟩

/-- Prefix restriction of `u : Fin (N 0) → Fin m → L'` to `Fin (N r)`. -/
def layerPrefix {m k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (r : Fin (k + 1)) : Fin (N r) → Fin m → L' :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩

/-- Nested subspace `U r = rowSpace (layerPrefix hN u r)`. -/
def layerSpace {m k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (r : Fin (k + 1)) : Submodule L' (Fin m → L') :=
  rowSpace (Matrix.of (layerPrefix hN u r))

lemma layerSpace_antitone {m k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') {r s : Fin (k + 1)} (hrs : r ≤ s) :
    layerSpace hN u s ≤ layerSpace hN u r := by
  rw [layerSpace, layerSpace, rowSpace, rowSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (hN hrs)⟩, rfl⟩

lemma layerPrefix_linearIndependent {m k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → L'} (hli : LinearIndependent L' u) (r : Fin (k + 1)) :
    LinearIndependent L' (layerPrefix hN u r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c0 : Fin (N 0) → L' := fun j => if hj : (j : ℕ) < N r then c ⟨j, hj⟩ else 0
  have hc0 : ∑ j : Fin (N 0), c0 j • u j = 0 := by
    rw [sum_fin_split (hN (Fin.zero_le r)) (fun j => c0 j • u j)]
    have hhi : ∑ l : Fin (N 0 - N r),
        c0 ⟨N r + l.1, by omega⟩ • u ⟨N r + l.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun l _ => by
        have hnot : ¬(N r + l.1 < N r) := by omega
        simp [c0, dite_eq_right hnot]
    rw [hhi, add_zero, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c0, dite_eq_left i.2, layerPrefix]
  have hzero := Fintype.linearIndependent_iff.mp hli c0 hc0
  intro i
  have := hzero ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
  simpa [c0, dite_eq_left i.2] using this

lemma layerSpace_finrank {m k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → L'} (hli : LinearIndependent L' u) (r : Fin (k + 1)) :
    Module.finrank L' (layerSpace hN u r) = N r := by
  change Module.finrank L' (Submodule.span L' (Set.range (layerPrefix hN u r))) = N r
  rw [finrank_span_eq_card (layerPrefix_linearIndependent hN hli r), Fintype.card_fin]

/-- Helper for Lemma `lem:adapted`: build `v` and `isIn` on `Fin (N r₀)` for `r₀ = ⟨k - t, _⟩`
    by induction on `t ≤ k`. -/
lemma exists_adapted_prefix {m k m' : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (hli : LinearIndependent L' u)
    (S : Finset (Fin m)) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (Lvec : Fin m → L') (hLvec_ne : Lvec ≠ 0)
    (hLvec_W : Lvec ∈ supportedOn (layerSpace hN u (Fin.last k)) S)
    (hrk_pos : 0 < N (Fin.last k)) :
    ∀ t (ht : t ≤ k),
      let r₀ : Fin (k + 1) := ⟨k - t, by omega⟩
      ∃ (v : Fin (N r₀) → Fin m → L') (isIn : Fin (N r₀) → Bool),
        v ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.le_last r₀))⟩ = Lvec ∧
        isIn ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.le_last r₀))⟩ = true ∧
        LinearIndependent L' v ∧
        (∀ (r : Fin (k + 1)) (hr : r₀ ≤ r),
          (∀ j : Fin (N r), v ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ ∈ layerSpace hN u r) ∧
          (∀ j : Fin (N r),
            isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ = true →
              v ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ ∈ supportedOn (layerSpace hN u r) S) ∧
          supportedOn (layerSpace hN u r) S ≤ Submodule.span L'
            {x | ∃ (j : Fin (N r)),
              isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ = true ∧
              v ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ = x}) := by
  intro t
  induction t with
  | zero =>
    intro _ r₀
    have hr₀_eq : r₀ = Fin.last k := Fin.ext (by simp [r₀])
    let Uk := layerSpace hN u (Fin.last k)
    let Wk := supportedOn Uk S
    let dWk := Module.finrank L' Wk
    have hWk_le : Wk ≤ Uk := supportedOn_le Uk S
    let WLvec : Submodule L' (Fin m → L') := Submodule.span L' ({Lvec} : Set (Fin m → L'))
    have hWLvec_le : WLvec ≤ Wk := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hLvec_W)
    have hWLvec_dim : Module.finrank L' WLvec = 1 := finrank_span_singleton hLvec_ne
    let w0 : Fin 1 → Fin m → L' := fun _ => Lvec
    have hw0_li : LinearIndependent L' w0 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact (smul_eq_zero.mp (by simpa [w0] using hc)).resolve_right hLvec_ne
    have hw0_span : Submodule.span L' (Set.range w0) = WLvec := by
      congr 1; ext x; simp [w0]
    obtain ⟨hdW_pos, wW, hwW_li, hwW_span, hwW0⟩ :=
      extend_basis_submodule hWLvec_le hWLvec_dim (rfl : Module.finrank L' Wk = dWk)
        w0 hw0_li hw0_span
    have hUk_dim : Module.finrank L' Uk = N (Fin.last k) := layerSpace_finrank hN hli (Fin.last k)
    obtain ⟨hd_le, v_last, hv_li, hv_span, hv_match⟩ :=
      extend_basis_submodule hWk_le (rfl : Module.finrank L' Wk = dWk) hUk_dim wW hwW_li hwW_span
    let v : Fin (N r₀) → Fin m → L' := fun j => v_last ⟨j.1, by rw [← hr₀_eq]; exact j.2⟩
    let isIn : Fin (N r₀) → Bool := fun j => decide ((j : ℕ) < dWk)
    refine ⟨v, isIn, ?_, ?_, ?_, fun r hr => ?_⟩
    · change v_last ⟨0, _⟩ = Lvec
      have h0 := hv_match ⟨0, hdW_pos⟩
      have h1 := hwW0 ⟨0, Nat.lt_one_iff.mpr rfl⟩
      exact h0.trans h1
    · simp only [isIn, decide_eq_true_eq]
      dsimp only [dWk]
      omega
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ j : Fin (N (Fin.last k)), c ⟨j.1, by rw [hr₀_eq]; exact j.2⟩ • v_last j = 0 := by
        rw [← hc]
        refine Finset.sum_nbij (fun j : Fin (N (Fin.last k)) => (⟨j.1, by rw [hr₀_eq]; exact j.2⟩ : Fin (N r₀)))
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (N r₀) → ℕ) h))
          (fun j _ => ⟨⟨j.1, by rw [← hr₀_eq]; exact j.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have h0 := Fintype.linearIndependent_iff.mp hv_li _ hc'
      intro j
      simpa using h0 ⟨j.1, by rw [← hr₀_eq]; exact j.2⟩
    · have hr_eq : r = Fin.last k := Fin.ext (le_antisymm (Nat.le_of_lt_succ r.2) (by
        have : r₀.1 ≤ r.1 := hr
        rw [hr₀_eq] at this; exact this))
      subst hr_eq
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · change v_last ⟨j.1, j.2⟩ ∈ Uk
        rw [← hv_span]; exact Submodule.subset_span ⟨⟨j.1, j.2⟩, rfl⟩
      · have hlt : (j : ℕ) < dWk := by simpa [isIn] using hj
        have hveq : v ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ = wW ⟨j.1, hlt⟩ := by
          change v_last ⟨j.1, j.2⟩ = wW ⟨j.1, hlt⟩
          exact hv_match ⟨j.1, hlt⟩
        have hmem : wW ⟨j.1, hlt⟩ ∈ Submodule.span L' (Set.range wW) :=
          Submodule.subset_span ⟨⟨j.1, hlt⟩, rfl⟩
        rw [hwW_span] at hmem
        exact hveq ▸ hmem
      · change Wk ≤ Submodule.span L' _
        rw [← hwW_span, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hd_le⟩, ?_, ?_⟩
        · simp only [isIn, decide_eq_true_eq]
          exact i.2
        · exact hv_match i
  | succ t ih =>
    intro ht r_new
    have ht_le : t ≤ k := by omega
    obtain ⟨v_old, isIn_old, hv_old0, hisIn_old0, hv_old_li, hprop_old⟩ := ih ht_le
    let r_old : Fin (k + 1) := ⟨k - t, by omega⟩
    have hr_new_lt : r_new ≤ r_old := by show k - (t + 1) ≤ k - t; omega
    have hN_le : N r_old ≤ N r_new := hN hr_new_lt
    let U_old := layerSpace hN u r_old
    let U_new := layerSpace hN u r_new
    let W_old := supportedOn U_old S
    let W_new := supportedOn U_new S
    have hU_le : U_old ≤ U_new := layerSpace_antitone hN u hr_new_lt
    have hW_le : W_old ≤ W_new := fun x ⟨hxU, hxS⟩ => ⟨hU_le hxU, hxS⟩
    have hv_old_U : ∀ j : Fin (N r_old), v_old j ∈ U_old :=
      (hprop_old r_old le_rfl).1
    have hv_old_W : ∀ j : Fin (N r_old), isIn_old j = true → v_old j ∈ W_old :=
      (hprop_old r_old le_rfl).2.1
    have hW_old_span_le : W_old ≤ Submodule.span L' {x | ∃ j : Fin (N r_old), isIn_old j = true ∧ v_old j = x} :=
      (hprop_old r_old le_rfl).2.2
    have hU_old_span : Submodule.span L' (Set.range v_old) = U_old := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hv_old_U j)
      · rw [finrank_span_eq_card hv_old_li, Fintype.card_fin, layerSpace_finrank hN hli r_old]
    have hW_old_span : Submodule.span L' {x | ∃ j : Fin (N r_old), isIn_old j = true ∧ v_old j = x} = W_old := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        exact hv_old_W j hj
      · exact hW_old_span_le
    let W_old_in_new : Submodule L' W_new := Submodule.comap W_new.subtype W_old
    obtain ⟨CW, hCW_compl⟩ := Submodule.exists_isCompl W_old_in_new
    let dCW := Module.finrank L' CW
    obtain ⟨bCW_raw, hbCW_mem, hbCW_li, hbCW_span⟩ := exists_basis_tuple (L' := L') CW rfl
    let bCW : Fin dCW → Fin m → L' := fun l => (bCW_raw l : Fin m → L')
    have hbCW_Wnew : ∀ l, bCW l ∈ W_new := fun l => (bCW_raw l).2
    let M_comb : Fin (N r_old + dCW) → Fin m → L' := fun q =>
      if hq : (q : ℕ) < N r_old then v_old ⟨q, hq⟩ else bCW ⟨q.1 - N r_old, by omega⟩
    have hM_comb_Unew : ∀ q : Fin (N r_old + dCW), M_comb q ∈ U_new := by
      intro q; dsimp only [M_comb]; split_ifs
      · exact hU_le (hv_old_U _)
      · exact (hbCW_Wnew _).1
    have hM_comb_li : LinearIndependent L' M_comb := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let x_old : Fin m → L' := ∑ j : Fin (N r_old), c ⟨j.1, by omega⟩ • v_old j
      let x_CW_W : W_new := ∑ l : Fin dCW, c ⟨N r_old + l.1, by omega⟩ • bCW_raw l
      have hx_split : ∑ q : Fin (N r_old + dCW), c q • M_comb q = x_old + (x_CW_W : Fin m → L') := by
        rw [sum_fin_split (Nat.le_add_right (N r_old) dCW) (fun q => c q • M_comb q)]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun j _ => by simp [M_comb, j.2])
          (by
            have : (x_CW_W : Fin m → L') = ∑ l : Fin dCW,
                c ⟨N r_old + l.1, by omega⟩ • bCW l := by
              dsimp only [x_CW_W]
              rw [Submodule.coe_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Submodule.coe_smul_of_tower]
            rw [this]
            refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel_left (N r_old) dCW))
              (fun l : Fin (N r_old + dCW - N r_old) =>
                c ⟨N r_old + l.1, by omega⟩ • M_comb ⟨N r_old + l.1, by omega⟩)
              (fun l : Fin dCW => c ⟨N r_old + l.1, by omega⟩ • bCW l) fun l => ?_
            have hnot : ¬(N r_old + l.1 < N r_old) := by omega
            have hidx : (⟨N r_old + l.1 - N r_old, by omega⟩ : Fin dCW) =
                finCongr (Nat.add_sub_cancel_left (N r_old) dCW) l := Fin.ext (by dsimp; omega)
            dsimp only [M_comb]
            split_ifs
            exact congrArg (fun v => c ⟨N r_old + l.1, by omega⟩ • v) (congrArg bCW hidx))
      rw [hx_split] at hc
      have hx_old_U : x_old ∈ U_old := by
        rw [← hU_old_span]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx_CW_mem : x_CW_W ∈ CW :=
        Submodule.sum_mem CW fun l _ => Submodule.smul_mem CW _ (hbCW_mem l)
      have hproj_old : projOut eI x_old = 0 := by
        have hsum_proj : projOut eI (x_old + (x_CW_W : Fin m → L')) = 0 := by
          rw [hc, map_zero]
        rw [map_add, (mem_supportedOn_iff_projOut eI U_new _).mp x_CW_W.2 |>.2, add_zero] at hsum_proj
        exact hsum_proj
      have hx_old_W : x_old ∈ W_old := (mem_supportedOn_iff_projOut eI U_old x_old).mpr ⟨hx_old_U, hproj_old⟩
      let x_old_Wnew : W_new := ⟨x_old, hW_le hx_old_W⟩
      have hx_add0 : x_old_Wnew + x_CW_W = 0 := Subtype.ext hc
      have hx_eq : x_old_Wnew = -x_CW_W := eq_neg_of_add_eq_zero_left hx_add0
      have hboth : x_old_Wnew ∈ W_old_in_new ⊓ CW := ⟨hx_old_W, hx_eq ▸ CW.neg_mem hx_CW_mem⟩
      rw [hCW_compl.inf_eq_bot, Submodule.mem_bot] at hboth
      have hx_old_zero : x_old = 0 := congrArg Subtype.val hboth
      have hc_old : ∀ j : Fin (N r_old), c ⟨j.1, by omega⟩ = 0 :=
        Fintype.linearIndependent_iff.mp hv_old_li _ hx_old_zero
      have hx_CW_zero : x_CW_W = 0 := by rw [← neg_eq_zero, ← hx_eq, hboth]
      have hc_CW : ∀ l : Fin dCW, c ⟨N r_old + l.1, by omega⟩ = 0 :=
        Fintype.linearIndependent_iff.mp hbCW_li _ hx_CW_zero
      intro q
      by_cases hq : (q : ℕ) < N r_old
      · exact hc_old ⟨q, hq⟩
      · have hqeq : q = ⟨N r_old + (q.1 - N r_old), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hqeq]; exact hc_CW ⟨q.1 - N r_old, by omega⟩
    let A_sub : Submodule L' (Fin m → L') := Submodule.span L' (Set.range M_comb)
    have hA_le : A_sub ≤ U_new := Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hM_comb_Unew q)
    have hA_dim : Module.finrank L' A_sub = N r_old + dCW := by
      rw [finrank_span_eq_card hM_comb_li, Fintype.card_fin]
    have hUnew_dim : Module.finrank L' U_new = N r_new := layerSpace_finrank hN hli r_new
    obtain ⟨hcomb_le, v_new, hv_new_li, hv_new_span, hv_new_match⟩ :=
      extend_basis_submodule hA_le hA_dim hUnew_dim M_comb hM_comb_li rfl
    let isIn_new : Fin (N r_new) → Bool := fun j =>
      if hj : (j : ℕ) < N r_old then isIn_old ⟨j, hj⟩
      else decide ((j : ℕ) < N r_old + dCW)
    have hr_old_pos : 0 < N r_old := Nat.lt_of_lt_of_le hrk_pos (hN (Fin.le_last r_old))
    refine ⟨v_new, isIn_new, ?_, ?_, hv_new_li, fun r hr => ?_⟩
    · have h1 := hv_new_match ⟨0, by omega⟩
      have h2 : M_comb ⟨0, by omega⟩ = v_old ⟨0, hr_old_pos⟩ := by simp [M_comb, hr_old_pos]
      exact h1.trans (h2.trans hv_old0)
    · simp only [isIn_new, dite_eq_left hr_old_pos]
      exact hisIn_old0
    · by_cases hreq : r = r_new
      · subst hreq
        refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
        · change v_new j ∈ U_new
          rw [← hv_new_span]; exact Submodule.subset_span ⟨j, rfl⟩
        · dsimp only [isIn_new] at hj
          split_ifs at hj with hlt
          · have hveq : v_new j = v_old ⟨j.1, hlt⟩ := by
              have h1 := hv_new_match ⟨j.1, by omega⟩
              have h2 : M_comb ⟨j.1, by omega⟩ = v_old ⟨j.1, hlt⟩ := by simp [M_comb, hlt]
              exact h1.trans h2
            rw [hveq]; exact hW_le (hv_old_W ⟨j.1, hlt⟩ hj)
          · have hlt2 : (j : ℕ) < N r_old + dCW := by simpa using hj
            have hveq : v_new j = bCW ⟨j.1 - N r_old, by omega⟩ := by
              have h1 := hv_new_match ⟨j.1, hlt2⟩
              have h2 : M_comb ⟨j.1, hlt2⟩ = bCW ⟨j.1 - N r_old, by omega⟩ := by
                simp [M_comb, hlt]
              exact h1.trans h2
            rw [hveq]; exact hbCW_Wnew _
        · intro x hxWnew
          let xW : W_new := ⟨x, hxWnew⟩
          have hdecomp : ∃ y ∈ W_old_in_new, ∃ z ∈ CW, y + z = xW := by
            have := Submodule.mem_sup.mp (show xW ∈ W_old_in_new ⊔ CW by rw [hCW_compl.sup_eq_top]; trivial)
            exact this
          obtain ⟨y, hy, z, hz, hyz⟩ := hdecomp
          have hx_eq : x = (y : Fin m → L') + (z : Fin m → L') :=
            congrArg (fun w : W_new => (w : Fin m → L')) hyz.symm
          rw [hx_eq]
          refine Submodule.add_mem _ ?_ ?_
          · have hy_mem : (y : Fin m → L') ∈ Submodule.span L'
                {w | ∃ j : Fin (N r_old), isIn_old j = true ∧ v_old j = w} := by
              rw [hW_old_span]; exact hy
            refine Submodule.span_mono ?_ hy_mem
            rintro w ⟨j, hj_in, rfl⟩
            refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hN_le⟩, ?_, ?_⟩
            · simp [isIn_new, j.2, hj_in]
            · have h1 := hv_new_match ⟨j.1, by omega⟩
              have h2 : M_comb ⟨j.1, by omega⟩ = v_old j := by simp [M_comb, j.2]
              exact h1.trans h2
          · have hz_span : z ∈ Submodule.span L' (Set.range bCW_raw) := by
              rw [hbCW_span]; exact hz
            rw [Submodule.mem_span_range_iff_exists_fun] at hz_span
            obtain ⟨c, hc⟩ := hz_span
            have hz_eq : (z : Fin m → L') = ∑ l : Fin dCW, c l • bCW l := by
              have := congrArg (fun u : W_new => (u : Fin m → L')) hc
              simpa [bCW, Submodule.coe_sum, Submodule.coe_smul_of_tower] using this.symm
            rw [hz_eq]
            refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            refine ⟨⟨N r_old + l.1, by omega⟩, ?_, ?_⟩
            · have hnot : ¬(N r_old + l.1 < N r_old) := by omega
              simp [isIn_new, hnot]
            · have h1 := hv_new_match ⟨N r_old + l.1, by omega⟩
              have hnot : ¬(N r_old + l.1 < N r_old) := by omega
              have h2 : M_comb ⟨N r_old + l.1, by omega⟩ = bCW l := by
                simp only [M_comb, dite_eq_right hnot]
                congr 1; ext; dsimp; omega
              exact h1.trans h2
      · have hr_old_le : r_old ≤ r := by
          have : r_new.1 < r.1 := lt_of_le_of_ne hr (fun heq => hreq (Fin.ext heq.symm))
          change k - t ≤ r.1
          change k - (t + 1) < r.1 at this
          omega
        obtain ⟨h1_old, h2_old, h3_old⟩ := hprop_old r hr_old_le
        have hv_restrict : ∀ j : Fin (N r),
            v_new ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ =
              v_old ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr_old_le)⟩ := by
          intro j
          have hj_old : j.1 < N r_old := Nat.lt_of_lt_of_le j.2 (hN hr_old_le)
          have h1 := hv_new_match ⟨j.1, by omega⟩
          have h2 : M_comb ⟨j.1, by omega⟩ = v_old ⟨j.1, hj_old⟩ := by simp [M_comb, hj_old]
          exact h1.trans h2
        have hisIn_restrict : ∀ j : Fin (N r),
            isIn_new ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr)⟩ =
              isIn_old ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr_old_le)⟩ := by
          intro j
          have hj_old : j.1 < N r_old := Nat.lt_of_lt_of_le j.2 (hN hr_old_le)
          simp [isIn_new, hj_old]
        refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
        · rw [hv_restrict j]; exact h1_old j
        · rw [hisIn_restrict j] at hj; rw [hv_restrict j]; exact h2_old j hj
        · refine (h3_old).trans (Submodule.span_mono ?_)
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨j, by rwa [hisIn_restrict j], hv_restrict j⟩

/-- **Lemma `lem:adapted`:** Adapted nested basis `v : Fin (N 0) → Fin m → L'` of `U 0`
    together with block-lower-triangular change-of-basis matrices `P, Q`, indicator `isIn`,
    and induced outside tower `(N_out, u_out)`. -/
theorem exists_adapted_nested_basis {m k m' : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (hli : LinearIndependent L' u)
    (β : Fin (N (Fin.last k)) → L') (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin (N (Fin.last k)),
      β i * u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S}) :
    ∃ (hrk_pos : 0 < N (Fin.last k))
      (v : Fin (N 0) → Fin m → L')
      (isIn : Fin (N 0) → Bool)
      (P Q : Matrix (Fin (N 0)) (Fin (N 0)) L')
      (N_out : Fin (k + 1) → ℕ)
      (hN_out : Antitone N_out)
      (u_out : Fin (N_out 0) → Fin m' → L'),
      v ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ =
        (fun a => ∑ i : Fin (N (Fin.last k)),
          β i * u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a) ∧
      isIn ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ = true ∧
      LinearIndependent L' v ∧
      (∀ i : Fin (N 0), v i = ∑ j : Fin (N 0), P i j • u j) ∧
      (∀ i : Fin (N 0), u i = ∑ j : Fin (N 0), Q i j • v j) ∧
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ (r : Fin (k + 1)) (j : Fin (N r)) (i : Fin (N 0)),
        N r ≤ (i : ℕ) → P ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ i = 0) ∧
      (∀ (r : Fin (k + 1)) (i : Fin (N r)) (j : Fin (N 0)),
        N r ≤ (j : ℕ) → Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ j = 0) ∧
      (∀ j : Fin (N 0),
        P ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ j =
          if hj : (j : ℕ) < N (Fin.last k) then β ⟨j, hj⟩ else 0) ∧
      (∀ i : Fin (N 0), isIn i = true → ∀ a, a ∉ S → v i a = 0) ∧
      (∀ r : Fin (k + 1), N_out r =
        (Finset.univ.filter (fun j : Fin (N r) =>
          isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false)).card) ∧
      LinearIndependent L' u_out ∧
      (∀ (r : Fin (k + 1)),
        rowSpace (Matrix.of (layerPrefix hN_out u_out r)) =
          Submodule.map (projOut eI) (layerSpace hN u r)) ∧
      (∃ outEmb : Fin (N_out 0) ↪o Fin (N 0),
        (∀ idx : Fin (N_out 0), isIn (outEmb idx) = false) ∧
        (∀ r (idx : Fin (N_out r)),
          (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) < N r) ∧
        (∀ r (j : Fin (N r)),
          isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false →
          ∃ idx : Fin (N_out r),
            (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) = j.1) ∧
        (∀ idx : Fin (N_out 0), u_out idx = projOut eI (v (outEmb idx)))) := by
  have hrk_pos : 0 < N (Fin.last k) := by
    obtain ⟨i₀, _⟩ := hβ
    exact Nat.lt_of_le_of_lt (Nat.zero_le i₀.1) i₀.2
  let Lvec : Fin m → L' := fun a => ∑ i : Fin (N (Fin.last k)),
    β i * u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a
  have hLvec_sum : Lvec = ∑ i : Fin (N (Fin.last k)), β i • layerPrefix hN u (Fin.last k) i := by
    ext a; simp [Lvec, layerPrefix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLvec_ne : Lvec ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ := hβ
    have hli_last := layerPrefix_linearIndependent hN hli (Fin.last k)
    exact hi₀ (Fintype.linearIndependent_iff.mp hli_last β (hLvec_sum.symm.trans h0) i₀)
  have hLvec_U : Lvec ∈ layerSpace hN u (Fin.last k) := by
    rw [hLvec_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (β i) (Submodule.subset_span ⟨i, rfl⟩)
  have hLvec_W : Lvec ∈ supportedOn (layerSpace hN u (Fin.last k)) S := by
    refine ⟨hLvec_U, fun a ha => ?_⟩
    rw [hS] at ha
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  obtain ⟨v, isIn, hv0, hisIn0, hv_li, hprop⟩ :=
    exists_adapted_prefix hN u hli S eI Lvec hLvec_ne hLvec_W hrk_pos k le_rfl
  have hN0_zero : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
  let eN0 : Fin (N ⟨k - k, by omega⟩) ≃ Fin (N 0) :=
    (Fin.castOrderIso (by rw [hN0_zero])).toEquiv
  let v' : Fin (N 0) → Fin m → L' := fun i => v (eN0.symm i)
  let isIn' : Fin (N 0) → Bool := fun i => isIn (eN0.symm i)
  have hr0_pos : 0 < N 0 := Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))
  have hv'_0 : v' ⟨0, hr0_pos⟩ = Lvec := by
    have heq : eN0.symm ⟨0, hr0_pos⟩ = ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.le_last _))⟩ :=
      Fin.ext rfl
    change v (eN0.symm ⟨0, hr0_pos⟩) = Lvec
    rw [heq]; exact hv0
  have hisIn'_0 : isIn' ⟨0, hr0_pos⟩ = true := by
    have heq : eN0.symm ⟨0, hr0_pos⟩ = ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.le_last _))⟩ :=
      Fin.ext rfl
    change isIn (eN0.symm ⟨0, hr0_pos⟩) = true
    rw [heq]; exact hisIn0
  have hv'_li : LinearIndependent L' v' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i, c (eN0 i) • v i = 0 := by
      rw [← hc]
      refine Finset.sum_nbij eN0 (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        (fun _ _ _ _ h => eN0.injective h)
        (fun j _ => ⟨eN0.symm j, Finset.mem_coe.mpr (Finset.mem_univ _), eN0.apply_symm_apply j⟩)
        (fun i _ => by simp [v'])
    have h0 := Fintype.linearIndependent_iff.mp hv_li _ hc'
    intro i; simpa using h0 (eN0.symm i)
  have hv'_prop : ∀ r : Fin (k + 1),
      (∀ j : Fin (N r), v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ ∈ layerSpace hN u r) ∧
      (∀ j : Fin (N r),
        isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = true →
          v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ ∈ supportedOn (layerSpace hN u r) S) ∧
      supportedOn (layerSpace hN u r) S ≤ Submodule.span L'
        {x | ∃ j : Fin (N r),
          isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = true ∧
          v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = x} := by
    intro r
    have hr_le : (⟨k - k, by omega⟩ : Fin (k + 1)) ≤ r := by show k - k ≤ r.1; omega
    obtain ⟨h1, h2, h3⟩ := hprop r hr_le
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · have : eN0.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ =
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr_le)⟩ := Fin.ext rfl
      change v (eN0.symm _) ∈ _; rw [this]; exact h1 j
    · have : eN0.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ =
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr_le)⟩ := Fin.ext rfl
      change isIn (eN0.symm _) = true at hj
      change v (eN0.symm _) ∈ _; rw [this] at hj ⊢; exact h2 j hj
    · refine h3.trans (Submodule.span_mono ?_)
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨j, ?_, ?_⟩
      · have : eN0.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ =
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr_le)⟩ := Fin.ext rfl
        change isIn (eN0.symm _) = true; rwa [this]
      · have : eN0.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ =
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hr_le)⟩ := Fin.ext rfl
        change v (eN0.symm _) = _; rw [this]
  have hP_ex : ∀ r (j : Fin (N r)), ∃ row : Fin (N r) → L',
      v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ =
        ∑ i : Fin (N r), row i • layerPrefix hN u r i := by
    intro r j
    have hmem : v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ ∈
        Submodule.span L' (Set.range (layerPrefix hN u r)) := (hv'_prop r).1 j
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  have hQ_ex : ∀ r (i : Fin (N r)), ∃ row : Fin (N r) → L',
      layerPrefix hN u r i =
        ∑ j : Fin (N r), row j • v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ := by
    intro r i
    have hUr_span : layerSpace hN u r =
        Submodule.span L' (Set.range fun j : Fin (N r) =>
          v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hv'_prop r).1 j)
      · have hli_r : LinearIndependent L' (fun j : Fin (N r) =>
            v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let c0 : Fin (N 0) → L' := fun j => if hj : (j : ℕ) < N r then c ⟨j, hj⟩ else 0
          have hc0 : ∑ j : Fin (N 0), c0 j • v' j = 0 := by
            rw [sum_fin_split (hN (Fin.zero_le r)) (fun j => c0 j • v' j)]
            have hhi : ∑ l : Fin (N 0 - N r),
                c0 ⟨N r + l.1, by omega⟩ • v' ⟨N r + l.1, by omega⟩ = 0 :=
              Finset.sum_eq_zero fun l _ => by
                have hnot : ¬(N r + l.1 < N r) := by omega
                simp [c0, dite_eq_right hnot]
            rw [hhi, add_zero, ← hc]
            exact Finset.sum_congr rfl fun j _ => by simp [c0, dite_eq_left j.2]
          have h0 := Fintype.linearIndependent_iff.mp hv'_li c0 hc0
          intro l; simpa [c0, dite_eq_left l.2] using h0 ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩
        rw [finrank_span_eq_card hli_r, Fintype.card_fin, layerSpace_finrank hN hli r]
    have hmem : layerPrefix hN u r i ∈ Submodule.span L' (Set.range fun j : Fin (N r) =>
        v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) := by
      rw [← hUr_span]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨row, hrow⟩ := hmem
    exact ⟨row, hrow.symm⟩
  let P : Matrix (Fin (N 0)) (Fin (N 0)) L' :=
    Matrix.of fun i j => Classical.choose (hP_ex 0 i) j
  let Q : Matrix (Fin (N 0)) (Fin (N 0)) L' :=
    Matrix.of fun i j => Classical.choose (hQ_ex 0 i) j
  have hv'_eq_Pu : ∀ i : Fin (N 0), v' i = ∑ j : Fin (N 0), P i j • u j :=
    fun i => Classical.choose_spec (hP_ex 0 i)
  have hu_eq_Qv' : ∀ i : Fin (N 0), u i = ∑ j : Fin (N 0), Q i j • v' j :=
    fun i => Classical.choose_spec (hQ_ex 0 i)
  have hP_block : ∀ (r : Fin (k + 1)) (j : Fin (N r)) (i : Fin (N 0)),
      N r ≤ (i : ℕ) → P ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ i = 0 := by
    intro r j i hi_ge
    obtain ⟨row, hrow⟩ := hP_ex r j
    let row0 : Fin (N 0) → L' := fun l => if hl : (l : ℕ) < N r then row ⟨l, hl⟩ else 0
    have hrow0 : v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ =
        ∑ l : Fin (N 0), row0 l • u l := by
      rw [hrow, sum_fin_split (hN (Fin.zero_le r)) (fun l => row0 l • u l)]
      have hhi : ∑ l : Fin (N 0 - N r),
          row0 ⟨N r + l.1, by omega⟩ • u ⟨N r + l.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun l _ => by
          have hnot : ¬(N r + l.1 < N r) := by omega
          simp [row0, dite_eq_right hnot]
      rw [hhi, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [row0, dite_eq_left l.2, layerPrefix]
    have hdiff : ∑ l : Fin (N 0),
        (P ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ l - row0 l) • u l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hv'_eq_Pu _, ← hrow0, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hdiff i
    have hnot : ¬((i : ℕ) < N r) := by omega
    simpa [row0, dite_eq_right hnot] using sub_eq_zero.mp hcoeff
  have hQ_block : ∀ (r : Fin (k + 1)) (i : Fin (N r)) (j : Fin (N 0)),
      N r ≤ (j : ℕ) → Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ j = 0 := by
    intro r i j hj_ge
    obtain ⟨row, hrow⟩ := hQ_ex r i
    let row0 : Fin (N 0) → L' := fun l => if hl : (l : ℕ) < N r then row ⟨l, hl⟩ else 0
    have hrow0 : u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ =
        ∑ l : Fin (N 0), row0 l • v' l := by
      change layerPrefix hN u r i = _
      rw [hrow, sum_fin_split (hN (Fin.zero_le r)) (fun l => row0 l • v' l)]
      have hhi : ∑ l : Fin (N 0 - N r),
          row0 ⟨N r + l.1, by omega⟩ • v' ⟨N r + l.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun l _ => by
          have hnot : ¬(N r + l.1 < N r) := by omega
          simp [row0, dite_eq_right hnot]
      rw [hhi, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [row0, dite_eq_left l.2]
    have hdiff : ∑ l : Fin (N 0),
        (Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ l - row0 l) • v' l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hu_eq_Qv' _, ← hrow0, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hv'_li _ hdiff j
    have hnot : ¬((j : ℕ) < N r) := by omega
    simpa [row0, dite_eq_right hnot] using sub_eq_zero.mp hcoeff
  have hPQ : P * Q = 1 := by
    ext i l
    have hv1 : ∑ t : Fin (N 0), (P * Q) i t • v' t = ∑ t : Fin (N 0), (1 : Matrix _ _ L') i t • v' t := by
      have hL : ∑ t : Fin (N 0), (P * Q) i t • v' t = v' i := by
        rw [hv'_eq_Pu i]
        simp_rw [hu_eq_Qv', Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ t : Fin (N 0), (1 : Matrix _ _ L') i t • v' t = v' i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ t : Fin (N 0), ((P * Q) i t - (1 : Matrix _ _ L') i t) • v' t = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hv1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv'_li _ h0 l)
  have hQP : Q * P = 1 := by
    ext i l
    have hu1 : ∑ t : Fin (N 0), (Q * P) i t • u t = ∑ t : Fin (N 0), (1 : Matrix _ _ L') i t • u t := by
      have hL : ∑ t : Fin (N 0), (Q * P) i t • u t = u i := by
        rw [hu_eq_Qv' i]
        simp_rw [hv'_eq_Pu, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_smul]; rfl
      have hR : ∑ t : Fin (N 0), (1 : Matrix _ _ L') i t • u t = u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 : ∑ t : Fin (N 0), ((Q * P) i t - (1 : Matrix _ _ L') i t) • u t = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hu1, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 l)
  have hP0_eq_β : ∀ j : Fin (N 0),
      P ⟨0, hr0_pos⟩ j = if hj : (j : ℕ) < N (Fin.last k) then β ⟨j, hj⟩ else 0 := by
    intro j
    let row0 : Fin (N 0) → L' := fun l =>
      if hl : (l : ℕ) < N (Fin.last k) then β ⟨l, hl⟩ else 0
    have hrow0 : v' ⟨0, hr0_pos⟩ = ∑ l : Fin (N 0), row0 l • u l := by
      rw [hv'_0, hLvec_sum, sum_fin_split (hN (Fin.zero_le (Fin.last k))) (fun l => row0 l • u l)]
      have hhi : ∑ l : Fin (N 0 - N (Fin.last k)),
          row0 ⟨N (Fin.last k) + l.1, by omega⟩ • u ⟨N (Fin.last k) + l.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun l _ => by
          have hnot : ¬(N (Fin.last k) + l.1 < N (Fin.last k)) := by omega
          simp [row0, dite_eq_right hnot]
      rw [hhi, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [row0, dite_eq_left l.2, layerPrefix]
    have hdiff : ∑ l : Fin (N 0), (P ⟨0, hr0_pos⟩ l - row0 l) • u l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hv'_eq_Pu _, ← hrow0, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hdiff j
    exact sub_eq_zero.mp hcoeff
  let N_out : Fin (k + 1) → ℕ := fun r =>
    (Finset.univ.filter (fun j : Fin (N r) =>
      isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false)).card
  have hN_out : Antitone N_out := by
    intro r s hrs
    refine Finset.card_le_card_of_injOn
      (fun j : Fin (N s) => ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN hrs)⟩)
      (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj)
      (fun _ _ _ _ hab => Fin.ext (Fin.mk.inj hab))
  let outSet0 : Finset (Fin (N 0)) := Finset.univ.filter (fun j => isIn' j = false)
  let outEmb0 : Fin (N_out 0) ↪o Fin (N 0) := outSet0.orderEmbOfFin rfl
  let u_out : Fin (N_out 0) → Fin m' → L' := fun idx => projOut eI (v' (outEmb0 idx))
  have hu_out_li : LinearIndependent L' u_out := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : Fin m → L' := ∑ idx : Fin (N_out 0), c idx • v' (outEmb0 idx)
    have hx_U0 : x ∈ layerSpace hN u 0 :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ((hv'_prop 0).1 _)
    have hx_proj : projOut eI x = 0 := by
      dsimp only [x]; rw [map_sum]; simpa [u_out] using hc
    have hx_W0 : x ∈ supportedOn (layerSpace hN u 0) S :=
      (mem_supportedOn_iff_projOut eI (layerSpace hN u 0) x).mpr ⟨hx_U0, hx_proj⟩
    have hx_as_sum : ∃ d' : Fin (N 0) → L',
        (∀ j, isIn' j = false → d' j = 0) ∧
        x = ∑ j : Fin (N 0), d' j • v' j := by
      have hxW' : x ∈ Submodule.span L'
          (Set.range fun j : {j : Fin (N 0) // isIn' j = true} => v' j.1) := by
        refine ((hv'_prop 0).2.2.trans (Submodule.span_mono ?_)) hx_W0
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hxW'
      obtain ⟨g, hg⟩ := hxW'
      refine ⟨fun j => if hj : isIn' j = true then g ⟨j, hj⟩ else 0, fun j hj => by
        have hne : isIn' j ≠ true := by simp [hj]
        simp [hne], ?_⟩
      rw [← hg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N 0) => isIn' j = true)]
      have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin (N 0) => ¬(isIn' j = true)),
          (if hj : isIn' j = true then g ⟨j, hj⟩ else 0) • v' j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hhi, add_zero, ← Finset.sum_attach (Finset.univ.filter (fun j : Fin (N 0) => isIn' j = true))]
      symm
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun a => ?_
      have ha : isIn' a.1 = true := (Finset.mem_filter.mp a.2).2
      simp [ha]
      rfl
    obtain ⟨d', hd'_false, hd'_eq⟩ := hx_as_sum
    let c_tot : Fin (N 0) → L' := fun j =>
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin (N_out 0) => outEmb0 idx = j), c idx) - d' j
    have hc_tot : ∑ j : Fin (N 0), c_tot j • v' j = 0 := by
      simp_rw [c_tot, sub_smul, Finset.sum_sub_distrib, ← hd'_eq]
      have hsum_c : ∑ j : Fin (N 0),
          (∑ idx ∈ Finset.univ.filter (fun idx => outEmb0 idx = j), c idx) • v' j = x := by
        simp_rw [Finset.sum_smul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => by simp
      rw [hsum_c, sub_self]
    have hc_tot_zero := Fintype.linearIndependent_iff.mp hv'_li c_tot hc_tot
    intro idx
    have hmem : outEmb0 idx ∈ outSet0 := Finset.orderEmbOfFin_mem outSet0 rfl idx
    have hfalse : isIn' (outEmb0 idx) = false := (Finset.mem_filter.mp hmem).2
    have h0 := hc_tot_zero (outEmb0 idx)
    have hd0 := hd'_false (outEmb0 idx) hfalse
    have hfilt : Finset.univ.filter (fun idx' => outEmb0 idx' = outEmb0 idx) = {idx} := by
      ext idx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => outEmb0.injective h, fun h => h ▸ rfl⟩
    dsimp only [c_tot] at h0
    rw [hfilt, Finset.sum_singleton, hd0, sub_zero] at h0
    exact h0
  have hmem_prefix : ∀ r : Fin (k + 1), ∀ idx : Fin (N_out r),
      (outEmb0 ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) < N r := by
    intro r idx
    let subSet : Finset (Fin (N 0)) :=
      Finset.univ.filter (fun j : Fin (N 0) => isIn' j = false ∧ (j : ℕ) < N r)
    have hcard_sub : subSet.card = N_out r := by
      change subSet.card = (Finset.univ.filter (fun j : Fin (N r) =>
        isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false)).card
      symm
      refine Finset.card_nbij (fun j : Fin (N r) => ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩)
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, subSet] at hj ⊢
          exact ⟨hj, j.2⟩)
        (fun _ _ _ _ hab => Fin.ext (Fin.mk.inj hab))
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, subSet] at hj
          exact ⟨⟨j.1, hj.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩), Fin.ext rfl⟩)
    by_contra hge
    push Not at hge
    have hrange : ∀ j ∈ subSet, ∃ idx' : Fin (N_out 0), outEmb0 idx' = j ∧ (idx' : ℕ) < idx.1 := by
      intro j hj
      have hj_out : j ∈ outSet0 := by
        simp only [subSet, outSet0, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      have hj_mem : j ∈ Set.range outEmb0 := by
        have := Finset.range_orderEmbOfFin outSet0 (rfl : outSet0.card = N_out 0)
        rw [this]; exact hj_out
      obtain ⟨idx', hidx'⟩ := hj_mem
      refine ⟨idx', hidx', ?_⟩
      by_contra hidx_ge
      push Not at hidx_ge
      have hle_fin : (⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : Fin (N_out 0)) ≤ idx' :=
        hidx_ge
      have hle_val : (outEmb0 ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) ≤
          (outEmb0 idx' : ℕ) := outEmb0.monotone hle_fin
      have hj_lt : (j : ℕ) < N r := (Finset.mem_filter.mp hj).2.2
      rw [hidx'] at hle_val
      omega
    have hsub_le_range : subSet.card ≤ idx.1 := by
      calc subSet.card
          ≤ (Finset.range idx.1).card := by
            refine Finset.card_le_card_of_injOn
              (fun j => if hj : j ∈ subSet then (Classical.choose (hrange j hj)).1 else 0)
              (fun j hj => by
                simp only [Finset.mem_coe] at hj
                simp only [hj, dite_true]
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Classical.choose_spec (hrange j hj)).2))
              (fun a ha b hb hab => by
                simp only [Finset.mem_coe] at ha hb
                simp only [ha, hb, dite_true] at hab
                have ha_eq := (Classical.choose_spec (hrange a ha)).1
                have hb_eq := (Classical.choose_spec (hrange b hb)).1
                rw [← ha_eq, ← hb_eq, Fin.ext hab])
        _ = idx.1 := Finset.card_range idx.1
    omega
  have hsurj_out : ∀ r : Fin (k + 1), ∀ j : Fin (N r),
      isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false →
      ∃ idx : Fin (N_out r),
        (outEmb0 ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) = j.1 := by
    intro r j hj_false
    let filtR := Finset.univ.filter (fun j' : Fin (N r) =>
      isIn' ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (hN (Fin.zero_le r))⟩ = false)
    let f : Fin (N_out r) → Fin (N r) := fun idx =>
      ⟨(outEmb0 ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩).1, hmem_prefix r idx⟩
    have hf_mem : ∀ idx : Fin (N_out r), f idx ∈ filtR := fun idx => by
      simp only [filtR, Finset.mem_filter, Finset.mem_univ, true_and, f]
      have hmem := Finset.orderEmbOfFin_mem outSet0 rfl ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩
      exact (Finset.mem_filter.mp hmem).2
    have hf_inj : Function.Injective f := fun a b hab => by
      have h1 : (outEmb0 ⟨a.1, Nat.lt_of_lt_of_le a.2 (hN_out (Fin.zero_le r))⟩ : Fin (N 0)) =
          outEmb0 ⟨b.1, Nat.lt_of_lt_of_le b.2 (hN_out (Fin.zero_le r))⟩ :=
        Fin.ext (congrArg (Fin.val : Fin (N r) → ℕ) hab)
      exact Fin.ext (congrArg (Fin.val : Fin (N_out 0) → ℕ) (outEmb0.injective h1))
    have himg_eq : Finset.image f Finset.univ = filtR := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
        exact hf_mem idx
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hj_filt : j ∈ filtR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_false⟩
    rw [← himg_eq, Finset.mem_image] at hj_filt
    obtain ⟨idx, _, hidx⟩ := hj_filt
    exact ⟨idx, congrArg Fin.val hidx⟩
  have hu_out_span : ∀ r : Fin (k + 1),
      rowSpace (Matrix.of (layerPrefix hN_out u_out r)) =
        Submodule.map (projOut eI) (layerSpace hN u r) := by
    intro r
    apply le_antisymm
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      refine Submodule.mem_map.mpr ⟨v' ⟨(outEmb0 ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩).1,
        Nat.lt_of_lt_of_le (hmem_prefix r idx) (hN (Fin.zero_le r))⟩, ?_, rfl⟩
      exact (hv'_prop r).1 ⟨_, hmem_prefix r idx⟩
    · rw [Submodule.map_le_iff_le_comap, layerSpace, rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change projOut eI (layerPrefix hN u r i) ∈ rowSpace (Matrix.of (layerPrefix hN_out u_out r))
      let j_row : Fin (N 0) → L' := Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
      have hui : layerPrefix hN u r i = ∑ j : Fin (N r),
          j_row ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ •
            v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ := by
        change u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ = _
        rw [hu_eq_Qv' _, sum_fin_split (hN (Fin.zero_le r)) (fun j => j_row j • v' j)]
        have hhi : ∑ l : Fin (N 0 - N r),
            j_row ⟨N r + l.1, by omega⟩ • v' ⟨N r + l.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun l _ => by
            dsimp only [j_row]
            rw [hQ_block r i ⟨N r + l.1, by omega⟩ (by dsimp; omega), zero_smul]
        rw [hhi, add_zero]
      rw [hui, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hjt : isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = true
      · have hW : v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ ∈
            supportedOn (layerSpace hN u r) S := (hv'_prop r).2.1 j hjt
        rw [(mem_supportedOn_iff_projOut eI (layerSpace hN u r) _).mp hW |>.2]
        exact Submodule.zero_mem _
      · have hjf : isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false := by
          cases hisIn : isIn' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩
          · rfl
          · exact absurd hisIn hjt
        obtain ⟨idx, hidx⟩ := hsurj_out r j hjf
        have hveq : projOut eI (v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) =
            layerPrefix hN_out u_out r idx := by
          change projOut eI (v' ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) =
            projOut eI (v' (outEmb0 ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩))
          congr 2; ext; exact hidx.symm
        rw [hveq]
        exact Submodule.subset_span ⟨idx, rfl⟩
  have houtEmb_false : ∀ idx : Fin (N_out 0), isIn' (outEmb0 idx) = false := fun idx =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem outSet0 rfl idx)).2
  exact ⟨hrk_pos, v', isIn', P, Q, N_out, hN_out, u_out,
    hv'_0, hisIn'_0, hv'_li, hv'_eq_Pu, hu_eq_Qv', hPQ, hQP,
    hP_block, hQ_block, hP0_eq_β, fun i hi a ha => ((hv'_prop 0).2.1 i hi).2 a ha,
    fun _ => rfl, hu_out_li, hu_out_span,
    outEmb0, houtEmb_false, hmem_prefix, hsurj_out, fun _ => rfl⟩

end AdaptedBasis

/-! ### Section 2: Elementary tower conjugations and Universal Fiber Conjugation (Lemma `lem:conj`) -/

section FiberConjugation

variable {L' : Type*} [Field L']

section LiftBasisChange

/-- Number of elements of `I` strictly below `r₀` (in layers `< r₀`). -/
def belowLayerCount {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (I : Finset (LayerIdx (k + 1) N)) : ℕ :=
  (I.filter (fun e => e.1 < r₀)).card

/-- Restriction of `I : Finset (LayerIdx (k + 1) N)` to layer `r₀`. -/
def layerSlice {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (I : Finset (LayerIdx (k + 1) N)) : Finset (Fin (N r₀)) :=
  Finset.univ.filter (fun i : Fin (N r₀) => (⟨r₀, i⟩ : LayerIdx (k + 1) N) ∈ I)

/-- Removal of layer `r₀` from `I`. -/
def layerRest {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (I : Finset (LayerIdx (k + 1) N)) : Finset (LayerIdx (k + 1) N) :=
  I.filter (fun e => e.1 ≠ r₀)

/-- Reassemble `I` from `(I_r, I_rest)`. -/
def layerCombine {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (Ir : Finset (Fin (N r₀))) (Irest : Finset (LayerIdx (k + 1) N)) :
    Finset (LayerIdx (k + 1) N) :=
  Ir.image (fun i => (⟨r₀, i⟩ : LayerIdx (k + 1) N)) ∪ Irest.filter (fun e => e.1 ≠ r₀)

lemma layerCombine_slice_rest {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (I : Finset (LayerIdx (k + 1) N)) :
    layerCombine r₀ (layerSlice r₀ I) (layerRest r₀ I) = I := by
  ext ⟨r, i⟩
  simp only [layerCombine, layerSlice, layerRest, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, heq⟩ | ⟨hmem, _⟩)
    · rw [← heq]; exact hj
    · exact hmem.1
  · intro hmem
    by_cases hr : r = r₀
    · subst hr; left; exact ⟨i, hmem, rfl⟩
    · right; exact ⟨⟨hmem, hr⟩, hr⟩

lemma layerSlice_layerCombine {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (Ir : Finset (Fin (N r₀))) {Irest : Finset (LayerIdx (k + 1) N)} :
    layerSlice r₀ (layerCombine r₀ Ir Irest) = Ir := by
  ext i
  simp only [layerSlice, layerCombine, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨j, hj, heq⟩ | ⟨_, hne⟩)
    · have : j = i := eq_of_heq (Sigma.ext_iff.mp heq).2
      rwa [← this]
    · exact absurd rfl hne
  · intro hi; left; exact ⟨i, hi, rfl⟩

lemma layerRest_layerCombine {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (Ir : Finset (Fin (N r₀))) {Irest : Finset (LayerIdx (k + 1) N)}
    (hrest : ∀ e ∈ Irest, e.1 ≠ r₀) :
    layerRest r₀ (layerCombine r₀ Ir Irest) = Irest := by
  ext ⟨r, i⟩
  simp only [layerRest, layerCombine, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, _, heq⟩ | ⟨hmem, _⟩, hne⟩
    · have : r₀ = r := (Sigma.ext_iff.mp heq).1
      exact absurd this.symm hne
    · exact hmem
  · intro hmem
    have hne := hrest ⟨r, i⟩ hmem
    exact ⟨Or.inr ⟨hmem, hne⟩, hne⟩

lemma belowLayerCount_layerCombine {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (Ir : Finset (Fin (N r₀))) (Irest : Finset (LayerIdx (k + 1) N)) :
    belowLayerCount r₀ (layerCombine r₀ Ir Irest) =
      (Irest.filter (fun e => e.1 ≠ r₀ ∧ e.1 < r₀)).card := by
  unfold belowLayerCount
  congr 1
  ext ⟨r, i⟩
  simp only [layerCombine, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, _, heq⟩ | ⟨hmem, hne⟩, hlt⟩
    · have hr : r₀ = r := (Sigma.ext_iff.mp heq).1
      exact absurd hr (ne_of_gt hlt)
    · exact ⟨hmem, hne, hlt⟩
  · rintro ⟨hmem, hne, hlt⟩
    exact ⟨Or.inr ⟨hmem, hne⟩, hlt⟩

lemma layerSlice_erase {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (i : Fin (N r₀)) (I : Finset (LayerIdx (k + 1) N)) :
    layerSlice r₀ (I.erase ⟨r₀, i⟩) = (layerSlice r₀ I).erase i := by
  ext j
  simp only [layerSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨hji, hjI⟩
    exact ⟨fun h => hji (by subst h; rfl), hjI⟩
  · rintro ⟨hji, hjI⟩
    exact ⟨fun h => hji (eq_of_heq (Sigma.ext_iff.mp h).2), hjI⟩

lemma layerRest_erase_layer {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (i : Fin (N r₀)) (I : Finset (LayerIdx (k + 1) N)) :
    layerRest r₀ (I.erase ⟨r₀, i⟩) = layerRest r₀ I := by
  ext ⟨r, j⟩
  simp only [layerRest, Finset.mem_filter, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨⟨_, hjI⟩, hr⟩; exact ⟨hjI, hr⟩
  · rintro ⟨hjI, hr⟩; exact ⟨⟨fun h => hr (Sigma.ext_iff.mp h).1, hjI⟩, hr⟩

lemma layerSlice_insert {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (i : Fin (N r₀)) (I : Finset (LayerIdx (k + 1) N)) :
    layerSlice r₀ (insert ⟨r₀, i⟩ I) = insert i (layerSlice r₀ I) := by
  ext j
  simp only [layerSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · left; exact eq_of_heq (Sigma.ext_iff.mp h).2
    · right; exact h
  · rintro (rfl | h)
    · left; rfl
    · right; exact h

lemma layerRest_insert_layer {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (i : Fin (N r₀)) (I : Finset (LayerIdx (k + 1) N)) :
    layerRest r₀ (insert ⟨r₀, i⟩ I) = layerRest r₀ I := by
  ext ⟨r, j⟩
  simp only [layerRest, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨heq | h, hne⟩
    · exact absurd (Sigma.ext_iff.mp heq).1 hne
    · exact ⟨h, hne⟩
  · rintro ⟨h, hne⟩; exact ⟨Or.inr h, hne⟩

lemma extSign_layer_eq_fin {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (i : Fin (N r₀)) (I : Finset (LayerIdx (k + 1) N)) :
    TowerMod.extSign ⟨r₀, i⟩ I =
      (-1 : ℤ) ^ belowLayerCount r₀ I * ExtMod.extSign i (layerSlice r₀ I) := by
  unfold TowerMod.extSign ExtMod.extSign belowLayerCount
  rw [← pow_add]
  congr 1
  let filtTot := I.filter (fun e' => e' < (⟨r₀, i⟩ : LayerIdx (k + 1) N))
  let filtLow := I.filter (fun e' => e'.1 < r₀)
  let filtEq := (layerSlice r₀ I).filter (fun j => j < i)
  have hdisj : Disjoint filtLow (filtEq.image (fun j => (⟨r₀, j⟩ : LayerIdx (k + 1) N))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    rw [Finset.mem_image] at hx2
    obtain ⟨j, _, rfl⟩ := hx2
    exact ne_of_lt hx1.2 rfl
  have hunion : filtTot = filtLow ∪ filtEq.image (fun j => (⟨r₀, j⟩ : LayerIdx (k + 1) N)) := by
    ext ⟨r, l⟩
    simp only [filtTot, filtLow, filtEq, layerSlice, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and]
    rw [layerIdx_lt_iff]
    constructor
    · rintro ⟨hmem, hlt | ⟨rfl, hlt2⟩⟩
      · left; exact ⟨hmem, hlt⟩
      · right; exact ⟨l, ⟨hmem, hlt2⟩, rfl⟩
    · rintro (⟨hmem, hlt⟩ | ⟨j, ⟨hmem, hlt2⟩, heq⟩)
      · exact ⟨hmem, Or.inl hlt⟩
      · have : (⟨r₀, j⟩ : LayerIdx (k + 1) N) = ⟨r, l⟩ := heq
        rcases Sigma.ext_iff.mp this with ⟨rfl, hj⟩
        have hjl : j = l := eq_of_heq hj
        subst hjl
        exact ⟨hmem, Or.inr ⟨rfl, hlt2⟩⟩
  rw [show I.filter (fun e' => e' < (⟨r₀, i⟩ : LayerIdx (k + 1) N)) = filtTot from rfl,
      hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
  exact fun _ _ h => eq_of_heq (Sigma.ext_iff.mp h).2

lemma towerWeight_layerCombine {p k m : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (S : Finset (Fin m)) (Ir : Finset (Fin (N r₀))) {Irest : Finset (LayerIdx (k + 1) N)}
    (hrest : ∀ e ∈ Irest, e.1 ≠ r₀) :
    towerWeight p k S (layerCombine r₀ Ir Irest) =
      2 * (S.card : ℤ) +
      ((p ^ (k + 1) : ℤ) - 2 * (p ^ (r₀ : ℕ) : ℤ)) * (Ir.card : ℤ) +
      ∑ e ∈ Irest, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) := by
  unfold towerWeight
  have hdisj : Disjoint (Ir.image (fun i => (⟨r₀, i⟩ : LayerIdx (k + 1) N)))
      (Irest.filter (fun e => e.1 ≠ r₀)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1
    rw [Finset.mem_filter] at hx2
    obtain ⟨j, _, rfl⟩ := hx1
    exact hx2.2 rfl
  have hfilt : Irest.filter (fun e => e.1 ≠ r₀) = Irest :=
    Finset.filter_true_of_mem hrest
  rw [hfilt] at hdisj
  unfold layerCombine
  rw [hfilt, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => eq_of_heq (Sigma.ext_iff.mp h).2)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Lift a basis-change equivalence on `ExtMod L' 0 (N r₀)` to layer `r₀` of `TowerMod L' m (k + 1) N`. -/
def liftLayerEquiv {m k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (e : ExtMod L' 0 (N r₀) ≃ₗ[L'] ExtMod L' 0 (N r₀)) :
    TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N where
  toFun x q :=
    e (fun p0 => x (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) (∅, layerSlice r₀ q.2)
  invFun y q :=
    e.symm (fun p0 => y (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) (∅, layerSlice r₀ q.2)
  map_add' x y := by
    ext q
    have hfun : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
        (x + y) (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) =
        (fun p0 => x (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) +
        (fun p0 => y (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) := rfl
    rw [hfun, map_add]; rfl
  map_smul' c x := by
    ext q
    have hfun : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
        (c • x) (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) =
        c • (fun p0 => x (q.1, layerCombine r₀ p0.2 (layerRest r₀ q.2))) := rfl
    rw [hfun, map_smul]; rfl
  left_inv x := by
    ext ⟨S, I⟩
    dsimp only
    have hinner : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
        e (fun p0' => x (S, layerCombine r₀ p0'.2 (layerRest r₀ (layerCombine r₀ p0.2 (layerRest r₀ I)))))
          (∅, layerSlice r₀ (layerCombine r₀ p0.2 (layerRest r₀ I)))) =
        e (fun p0' => x (S, layerCombine r₀ p0'.2 (layerRest r₀ I))) := by
      ext ⟨M0, Ir⟩
      have hM0 : M0 = ∅ := Subsingleton.elim M0 ∅
      subst hM0
      dsimp only
      refine congrArg₂ (fun f p => e f p) ?_ ?_
      · ext ⟨M0', Ir'⟩
        dsimp only
        rw [layerRest_layerCombine r₀ Ir (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2)]
      · congr 1
        rw [layerSlice_layerCombine]
    rw [hinner, e.symm_apply_apply]
    dsimp only
    rw [layerCombine_slice_rest]
  right_inv y := by
    ext ⟨S, I⟩
    dsimp only
    have hinner : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
        e.symm (fun p0' => y (S, layerCombine r₀ p0'.2 (layerRest r₀ (layerCombine r₀ p0.2 (layerRest r₀ I)))))
          (∅, layerSlice r₀ (layerCombine r₀ p0.2 (layerRest r₀ I)))) =
        e.symm (fun p0' => y (S, layerCombine r₀ p0'.2 (layerRest r₀ I))) := by
      ext ⟨M0, Ir⟩
      have hM0 : M0 = ∅ := Subsingleton.elim M0 ∅
      subst hM0
      dsimp only
      refine congrArg₂ (fun f p => e.symm f p) ?_ ?_
      · ext ⟨M0', Ir'⟩
        dsimp only
        rw [layerRest_layerCombine r₀ Ir (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2)]
      · congr 1
        rw [layerSlice_layerCombine]
    rw [hinner, e.apply_symm_apply]
    dsimp only
    rw [layerCombine_slice_rest]

lemma liftLayerEquiv_symm {m k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (e : ExtMod L' 0 (N r₀) ≃ₗ[L'] ExtMod L' 0 (N r₀)) :
    (liftLayerEquiv (m := m) r₀ e).symm = liftLayerEquiv r₀ e.symm := rfl

lemma liftLayerEquiv_pres_card {n : ℕ} (e : ExtMod L' 0 n ≃ₗ[L'] ExtMod L' 0 n)
    (he_wt : ∀ h x, ExtMod.IsWeight 3 h x → ExtMod.IsWeight 3 h (e x))
    (h_card : ℕ) (x : ExtMod L' 0 n)
    (hx : ∀ Ir, Ir.card ≠ h_card → x (∅, Ir) = 0) :
    ∀ Ir, Ir.card ≠ h_card → e x (∅, Ir) = 0 := by
  intro Ir hne
  refine he_wt (h_card : ℤ) x ?_ ∅ Ir ?_
  · intro M0 Ir' hne'
    have hM0 : M0 = ∅ := Subsingleton.elim M0 ∅
    subst hM0
    apply hx Ir'
    unfold ExtMod.elemWeight at hne'
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add] at hne'
    omega
  · unfold ExtMod.elemWeight
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
    omega

lemma liftLayerEquiv_isTWeight {p k m : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (e : ExtMod L' 0 (N r₀) ≃ₗ[L'] ExtMod L' 0 (N r₀))
    (he_wt : ∀ h x, ExtMod.IsWeight 3 h x → ExtMod.IsWeight 3 h (e x))
    {h : ℤ} {x : TowerMod L' m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k h (liftLayerEquiv r₀ e x) := by
  intro S I hne
  change e (fun p0 => x (S, layerCombine r₀ p0.2 (layerRest r₀ I))) (∅, layerSlice r₀ I) = 0
  let c₀ := (layerSlice r₀ I).card
  let x_slice : ExtMod L' 0 (N r₀) := fun p0 => x (S, layerCombine r₀ p0.2 (layerRest r₀ I))
  let part : ℕ → ExtMod L' 0 (N r₀) := fun c p0 => if p0.2.card = c then x_slice p0 else 0
  have hx_decomp : x_slice = ∑ c ∈ Finset.range (N r₀ + 1), part c := by
    ext ⟨M0, Ir⟩
    rw [Finset.sum_apply, Finset.sum_eq_single Ir.card]
    · simp [part]
    · intro c _ hne_c; simp [part, Ne.symm hne_c]
    · intro hmem
      exfalso; apply hmem
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ Ir).trans (by simp)))
  have hpart_c₀ : part c₀ = 0 := by
    ext ⟨M0, Ir⟩
    dsimp only [part, x_slice]
    split_ifs with hcard
    · apply hx S (layerCombine r₀ Ir (layerRest r₀ I))
      have hwt1 := towerWeight_layerCombine (p := p) (k := k) r₀ S (layerSlice r₀ I)
        (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2)
      rw [layerCombine_slice_rest] at hwt1
      have hwt2 := towerWeight_layerCombine (p := p) (k := k) r₀ S Ir
        (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2)
      rw [hwt2, hcard, ← hwt1]
      exact hne
    · rfl
  change e x_slice (∅, layerSlice r₀ I) = 0
  rw [hx_decomp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = c₀
  · subst hc; rw [hpart_c₀, map_zero]; rfl
  · refine liftLayerEquiv_pres_card e he_wt c (part c) (fun Ir hne_ir => ?_) (layerSlice r₀ I) (Ne.symm hc)
    simp [part, hne_ir]

lemma liftLayerEquiv_mulA {m k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (e : ExtMod L' 0 (N r₀) ≃ₗ[L'] ExtMod L' 0 (N r₀))
    (g : SqZeroAlg L' m) (x : TowerMod L' m (k + 1) N) :
    liftLayerEquiv r₀ e (TowerMod.mulA g x) = TowerMod.mulA g (liftLayerEquiv r₀ e x) := by
  ext ⟨S, I⟩
  change e (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
      TowerMod.mulA g x (S, layerCombine r₀ p0.2 (layerRest r₀ I))) (∅, layerSlice r₀ I) =
    TowerMod.mulA g (liftLayerEquiv r₀ e x) (S, I)
  have hfun : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
      TowerMod.mulA g x (S, layerCombine r₀ p0.2 (layerRest r₀ I))) =
      ∑ J ∈ S.powerset, g.coeff J •
        (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
          x (S \ J, layerCombine r₀ p0.2 (layerRest r₀ I))) := by
    ext p0
    simp only [TowerMod.mulA_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, map_sum, Finset.sum_apply, TowerMod.mulA_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

lemma extSign_layer_ne {k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    {e' : LayerIdx (k + 1) N} (hne : e'.1 ≠ r₀)
    (Ir : Finset (Fin (N r₀))) {Irest : Finset (LayerIdx (k + 1) N)}
    (hrest : ∀ e ∈ Irest, e.1 ≠ r₀) :
    TowerMod.extSign e' (layerCombine r₀ Ir Irest) =
      (-1 : ℤ) ^ (if r₀ < e'.1 then Ir.card else 0) * TowerMod.extSign e' Irest := by
  unfold TowerMod.extSign
  rw [← pow_add]
  congr 1
  let A := (Ir.image (fun i => (⟨r₀, i⟩ : LayerIdx (k + 1) N))).filter (fun e'' => e'' < e')
  let B := Irest.filter (fun e'' => e'' < e')
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rw [Finset.mem_filter, Finset.mem_image] at hyA
    rw [Finset.mem_filter] at hyB
    obtain ⟨⟨j, _, rfl⟩, _⟩ := hyA
    exact hrest _ hyB.1 rfl
  have hun : (layerCombine r₀ Ir Irest).filter (fun e'' => e'' < e') = A ∪ B := by
    ext ⟨r, l⟩
    simp only [A, B, layerCombine, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, heq⟩ | ⟨hm, hr⟩, hlt⟩
      · exact Or.inl ⟨⟨j, hj, heq⟩, hlt⟩
      · exact Or.inr ⟨hm, hlt⟩
    · rintro (⟨⟨j, hj, heq⟩, hlt⟩ | ⟨hm, hlt⟩)
      · exact ⟨Or.inl ⟨j, hj, heq⟩, hlt⟩
      · exact ⟨Or.inr ⟨hm, hrest _ hm⟩, hlt⟩
  have hcard_hun : ((layerCombine r₀ Ir Irest).filter (fun e'' => e'' < e')).card = (A ∪ B).card :=
    congrArg Finset.card hun
  rw [hcard_hun, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with hlt_r
  · have hA : A = Ir.image (fun i => (⟨r₀, i⟩ : LayerIdx (k + 1) N)) := by
      dsimp only [A]
      rw [Finset.filter_true_of_mem]
      intro y hy
      rw [Finset.mem_image] at hy; obtain ⟨j, _, rfl⟩ := hy
      rw [layerIdx_lt_iff]; exact Or.inl hlt_r
    rw [hA, Finset.card_image_of_injective]
    exact fun _ _ h => eq_of_heq (Sigma.ext_iff.mp h).2
  · have hA : A = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy
      rw [Finset.mem_image] at hy; obtain ⟨j, _, rfl⟩ := hy
      rw [layerIdx_lt_iff]
      rintro (h1 | ⟨h1, _⟩)
      · exact hlt_r h1
      · exact hne h1.symm
    rw [hA, Finset.card_empty]

lemma liftLayerEquiv_eps_ne {m k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (e : ExtMod L' 0 (N r₀) ≃ₗ[L'] ExtMod L' 0 (N r₀))
    (he_wt : ∀ h x, ExtMod.IsWeight 3 h x → ExtMod.IsWeight 3 h (e x))
    {e' : LayerIdx (k + 1) N} (hne : e'.1 ≠ r₀) (x : TowerMod L' m (k + 1) N) :
    liftLayerEquiv r₀ e (TowerMod.eps e' x) = TowerMod.eps e' (liftLayerEquiv r₀ e x) := by
  ext ⟨S, I⟩
  simp only [liftLayerEquiv, LinearEquiv.coe_mk, TowerMod.eps_apply]
  by_cases heI : e' ∈ I
  · rw [ite_eq_left heI]
    let c₀ := (layerSlice r₀ I).card
    have hslice_er : layerSlice r₀ (I.erase e') = layerSlice r₀ I := by
      ext j; simp only [layerSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => hne (by subst h0; rfl), h⟩⟩
    have hsign_eq : ∀ Ir : Finset (Fin (N r₀)), Ir.card = c₀ →
        TowerMod.extSign e' (layerCombine r₀ Ir (layerRest r₀ I)) =
        TowerMod.extSign e' I := by
      intro Ir hcard
      rw [extSign_layer_ne r₀ hne Ir (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2),
          show TowerMod.extSign e' I =
            TowerMod.extSign e' (layerCombine r₀ (layerSlice r₀ I) (layerRest r₀ I))
            from by rw [layerCombine_slice_rest],
          extSign_layer_ne r₀ hne (layerSlice r₀ I) (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2),
          hcard]
    let x_lhs : ExtMod L' 0 (N r₀) := fun p0 =>
      TowerMod.eps e' x (S, layerCombine r₀ p0.2 (layerRest r₀ I))
    let x_rhs : ExtMod L' 0 (N r₀) := fun p0 =>
      x (S, layerCombine r₀ p0.2 (layerRest r₀ (I.erase e')))
    let partL : ℕ → ExtMod L' 0 (N r₀) := fun c p0 => if p0.2.card = c then x_lhs p0 else 0
    let partR : ℕ → ExtMod L' 0 (N r₀) := fun c p0 => if p0.2.card = c then x_rhs p0 else 0
    have hL_dec : x_lhs = ∑ c ∈ Finset.range (N r₀ + 1), partL c := by
      ext ⟨M0, Ir⟩; rw [Finset.sum_apply, Finset.sum_eq_single Ir.card]
      · simp [partL]
      · intro c _ hc; simp [partL, Ne.symm hc]
      · intro hm; exfalso; apply hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ Ir).trans (by simp)))
    have hR_dec : x_rhs = ∑ c ∈ Finset.range (N r₀ + 1), partR c := by
      ext ⟨M0, Ir⟩; rw [Finset.sum_apply, Finset.sum_eq_single Ir.card]
      · simp [partR]
      · intro c _ hc; simp [partR, Ne.symm hc]
      · intro hm; exfalso; apply hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ Ir).trans (by simp)))
    have hpart_rel : partL c₀ = (TowerMod.extSign e' I : L') • partR c₀ := by
      ext ⟨M0, Ir⟩
      dsimp only [partL, partR, x_lhs, x_rhs, Pi.smul_apply, smul_eq_mul]
      split_ifs with hc
      · rw [TowerMod.eps_apply]
        have he_comb : e' ∈ layerCombine r₀ Ir (layerRest r₀ I) := by
          rw [layerCombine, Finset.mem_union]
          right; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heI, hne⟩, hne⟩
        rw [ite_eq_left he_comb, hsign_eq Ir hc]
        have hrest_er : layerRest r₀ (I.erase e') = (layerRest r₀ I).erase e' := by
          ext ⟨r, j⟩; simp only [layerRest, Finset.mem_filter, Finset.mem_erase, ne_eq]; tauto
        rw [hrest_er]
        refine congrArg (fun J => (TowerMod.extSign e' I : L') * x (S, J)) ?_
        ext e₀
        simp only [Finset.mem_erase, layerCombine, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, ne_eq]
        constructor
        · rintro ⟨h1, ⟨l, hl, rfl⟩ | ⟨hmem, hr⟩⟩
          · exact Or.inl ⟨l, hl, rfl⟩
          · exact Or.inr ⟨⟨h1, hmem⟩, hr⟩
        · rintro (⟨l, hl, rfl⟩ | ⟨⟨h1, hmem⟩, hr⟩)
          · exact ⟨fun h0 => hne (congrArg Sigma.fst h0.symm), Or.inl ⟨l, hl, rfl⟩⟩
          · exact ⟨h1, Or.inr ⟨hmem, hr⟩⟩
      · rw [mul_zero]
    change e x_lhs (∅, layerSlice r₀ I) =
      (TowerMod.extSign e' I : L') * e x_rhs (∅, layerSlice r₀ (I.erase e'))
    rw [hslice_er, hL_dec, hR_dec, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = c₀
    · subst hc; rw [hpart_rel, map_smul, Pi.smul_apply, smul_eq_mul]
    · have h0L : e (partL c) (∅, layerSlice r₀ I) = 0 :=
        liftLayerEquiv_pres_card e he_wt c (partL c) (fun Ir h => by simp [partL, h]) _ (Ne.symm hc)
      have h0R : e (partR c) (∅, layerSlice r₀ I) = 0 :=
        liftLayerEquiv_pres_card e he_wt c (partR c) (fun Ir h => by simp [partR, h]) _ (Ne.symm hc)
      rw [h0L, h0R, mul_zero]
  · rw [ite_eq_right heI]
    let x_lhs : ExtMod L' 0 (N r₀) := fun p0 =>
      TowerMod.eps e' x (S, layerCombine r₀ p0.2 (layerRest r₀ I))
    have hx0 : x_lhs = 0 := by
      ext ⟨M0, Ir⟩
      dsimp only [x_lhs]
      rw [TowerMod.eps_apply]
      have hnot : e' ∉ layerCombine r₀ Ir (layerRest r₀ I) := by
        rw [layerCombine, Finset.mem_union]
        rintro (h | h)
        · rw [Finset.mem_image] at h; obtain ⟨j, _, hj⟩ := h; exact hne (by rw [← hj])
        · exact heI (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      rw [ite_eq_right hnot]; rfl
    change e x_lhs (∅, layerSlice r₀ I) = 0
    rw [hx0, map_zero]; rfl

lemma liftLayerEquiv_iota_ne {m k : ℕ} {N : Fin (k + 1) → ℕ} (r₀ : Fin (k + 1))
    (e : ExtMod L' 0 (N r₀) ≃ₗ[L'] ExtMod L' 0 (N r₀))
    (he_wt : ∀ h x, ExtMod.IsWeight 3 h x → ExtMod.IsWeight 3 h (e x))
    {e' : LayerIdx (k + 1) N} (hne : e'.1 ≠ r₀) (x : TowerMod L' m (k + 1) N) :
    liftLayerEquiv r₀ e (TowerMod.iota e' x) = TowerMod.iota e' (liftLayerEquiv r₀ e x) := by
  ext ⟨S, I⟩
  simp only [liftLayerEquiv, LinearEquiv.coe_mk, TowerMod.iota_apply]
  by_cases heI : e' ∉ I
  · rw [ite_eq_left heI]
    let c₀ := (layerSlice r₀ I).card
    have hslice_ins : layerSlice r₀ (insert e' I) = layerSlice r₀ I := by
      ext j; simp only [layerSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (fun h0 => hne (by rw [← h0])), fun h => Or.inr h⟩
    have hsign_eq : ∀ Ir : Finset (Fin (N r₀)), Ir.card = c₀ →
        TowerMod.extSign e' (layerCombine r₀ Ir (layerRest r₀ I)) =
        TowerMod.extSign e' I := by
      intro Ir hcard
      rw [extSign_layer_ne r₀ hne Ir (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2),
          show TowerMod.extSign e' I =
            TowerMod.extSign e' (layerCombine r₀ (layerSlice r₀ I) (layerRest r₀ I))
            from by rw [layerCombine_slice_rest],
          extSign_layer_ne r₀ hne (layerSlice r₀ I) (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2),
          hcard]
    let x_lhs : ExtMod L' 0 (N r₀) := fun p0 =>
      TowerMod.iota e' x (S, layerCombine r₀ p0.2 (layerRest r₀ I))
    let x_rhs : ExtMod L' 0 (N r₀) := fun p0 =>
      x (S, layerCombine r₀ p0.2 (layerRest r₀ (insert e' I)))
    let partL : ℕ → ExtMod L' 0 (N r₀) := fun c p0 => if p0.2.card = c then x_lhs p0 else 0
    let partR : ℕ → ExtMod L' 0 (N r₀) := fun c p0 => if p0.2.card = c then x_rhs p0 else 0
    have hL_dec : x_lhs = ∑ c ∈ Finset.range (N r₀ + 1), partL c := by
      ext ⟨M0, Ir⟩; rw [Finset.sum_apply, Finset.sum_eq_single Ir.card]
      · simp [partL]
      · intro c _ hc; simp [partL, Ne.symm hc]
      · intro hm; exfalso; apply hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ Ir).trans (by simp)))
    have hR_dec : x_rhs = ∑ c ∈ Finset.range (N r₀ + 1), partR c := by
      ext ⟨M0, Ir⟩; rw [Finset.sum_apply, Finset.sum_eq_single Ir.card]
      · simp [partR]
      · intro c _ hc; simp [partR, Ne.symm hc]
      · intro hm; exfalso; apply hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ Ir).trans (by simp)))
    have hpart_rel : partL c₀ = (TowerMod.extSign e' I : L') • partR c₀ := by
      ext ⟨M0, Ir⟩
      dsimp only [partL, partR, x_lhs, x_rhs, Pi.smul_apply, smul_eq_mul]
      split_ifs with hc
      · rw [TowerMod.iota_apply]
        have he_comb : e' ∉ layerCombine r₀ Ir (layerRest r₀ I) := by
          rw [layerCombine, Finset.mem_union]
          rintro (h | h)
          · rw [Finset.mem_image] at h; obtain ⟨j, _, hj⟩ := h; exact hne (by rw [← hj])
          · exact heI (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
        rw [ite_eq_left he_comb, hsign_eq Ir hc]
        have hrest_ins : layerRest r₀ (insert e' I) = insert e' (layerRest r₀ I) := by
          ext ⟨r, j⟩; simp only [layerRest, Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h, hr⟩ => h.elim Or.inl (fun hm => Or.inr ⟨hm, hr⟩),
                 fun h => h.elim (fun heq => ⟨Or.inl heq, by
                   have hfst := congrArg Sigma.fst heq; dsimp at hfst; rw [hfst]; exact hne⟩)
                   (fun ⟨hm, hr⟩ => ⟨Or.inr hm, hr⟩)⟩
        rw [hrest_ins]
        refine congrArg (fun J => (TowerMod.extSign e' I : L') * x (S, J)) ?_
        ext e₀
        simp only [Finset.mem_insert, layerCombine, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (heq | ⟨l, hl, rfl⟩ | ⟨hmem, hr⟩)
          · exact Or.inr ⟨Or.inl heq, by rw [heq]; exact hne⟩
          · exact Or.inl ⟨l, hl, rfl⟩
          · exact Or.inr ⟨Or.inr hmem, hr⟩
        · rintro (⟨l, hl, rfl⟩ | ⟨heq | hmem, hr⟩)
          · exact Or.inr (Or.inl ⟨l, hl, rfl⟩)
          · exact Or.inl heq
          · exact Or.inr (Or.inr ⟨hmem, hr⟩)
      · rw [mul_zero]
    change e x_lhs (∅, layerSlice r₀ I) =
      (TowerMod.extSign e' I : L') * e x_rhs (∅, layerSlice r₀ (insert e' I))
    rw [hslice_ins, hL_dec, hR_dec, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = c₀
    · subst hc; rw [hpart_rel, map_smul, Pi.smul_apply, smul_eq_mul]
    · have h0L : e (partL c) (∅, layerSlice r₀ I) = 0 :=
        liftLayerEquiv_pres_card e he_wt c (partL c) (fun Ir h => by simp [partL, h]) _ (Ne.symm hc)
      have h0R : e (partR c) (∅, layerSlice r₀ I) = 0 :=
        liftLayerEquiv_pres_card e he_wt c (partR c) (fun Ir h => by simp [partR, h]) _ (Ne.symm hc)
      rw [h0L, h0R, mul_zero]
  · rw [ite_eq_right heI]
    let x_lhs : ExtMod L' 0 (N r₀) := fun p0 =>
      TowerMod.iota e' x (S, layerCombine r₀ p0.2 (layerRest r₀ I))
    have hx0 : x_lhs = 0 := by
      ext ⟨M0, Ir⟩
      dsimp only [x_lhs]
      rw [TowerMod.iota_apply]
      have hin : e' ∈ layerCombine r₀ Ir (layerRest r₀ I) := by
        rw [layerCombine, Finset.mem_union]
        right; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨not_not.mp heI, hne⟩, hne⟩
      rw [ite_eq_right (not_not.mpr hin)]; rfl
    change e x_lhs (∅, layerSlice r₀ I) = 0
    rw [hx0, map_zero]; rfl

private lemma mulA_sum_left {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SqZeroAlg R m) (x : TowerMod R m k N) :
    TowerMod.mulA (∑ i ∈ s, f i) x = ∑ i ∈ s, TowerMod.mulA (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [TowerMod.mulA_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, TowerMod.mulA_add_left, ih]

private lemma mulA_sum_right {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}
    {ι : Type*} (a : SqZeroAlg R m) (s : Finset ι) (f : ι → TowerMod R m k N) :
    TowerMod.mulA a (∑ i ∈ s, f i) = ∑ i ∈ s, TowerMod.mulA a (f i) :=
  map_sum (TowerMod.mulALin a) f s

/-- Single-layer matrix conjugation of `genTowerDiff` via `liftLayerEquiv`. -/
lemma exists_single_layer_basis_change_conj {p k m : ℕ} {N : Fin (k + 1) → ℕ}
    (r₀ : Fin (k + 1)) (M : Matrix (Fin (N r₀)) (Fin (N r₀)) L') (hM : M.det ≠ 0) :
    ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ (a : LayerIdx (k + 1) N → SqZeroAlg L' m) (b : Fin (N (Fin.last k)) → SqZeroAlg L' m) x,
        Φ (genTowerDiff a b (Φ.symm x)) =
          genTowerDiff
            (fun e => if hr : e.1 = r₀ then
              ∑ j : Fin (N r₀), M ⟨e.2.1, hr ▸ e.2.2⟩ j • a ⟨r₀, j⟩ else a e)
            (fun i => if hr : Fin.last k = r₀ then
              ∑ j : Fin (N r₀), M⁻¹ j ⟨i.1, hr ▸ i.2⟩ • b ⟨j.1, hr.symm ▸ j.2⟩ else b i) x) := by
  obtain ⟨e, he_wt, he_inv, he_conj⟩ :=
    AdditiveBases.exists_basis_change_conj (m := 0) (p := 3) M hM
  let Φ := liftLayerEquiv (m := m) r₀ e
  refine ⟨Φ, fun h x hx => liftLayerEquiv_isTWeight r₀ e he_wt hx,
    fun h y hy => liftLayerEquiv_isTWeight r₀ e.symm he_inv hy, fun a b x => ?_⟩
  have heps_conj : ∀ (j₀ : Fin (N r₀)) (y : TowerMod L' m (k + 1) N),
      Φ (TowerMod.eps ⟨r₀, j₀⟩ (Φ.symm y)) =
        ∑ i₀ : Fin (N r₀), M i₀ j₀ • TowerMod.eps ⟨r₀, i₀⟩ y := by
    intro j₀ y
    ext ⟨S, I⟩
    rw [Finset.sum_apply]
    let y_slice : ExtMod L' 0 (N r₀) := fun p0 => y (S, layerCombine r₀ p0.2 (layerRest r₀ I))
    have hlhs : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
        TowerMod.eps ⟨r₀, j₀⟩
          (fun q => e.symm (fun p0' => y (q.1, layerCombine r₀ p0'.2 (layerRest r₀ q.2)))
            (∅, layerSlice r₀ q.2))
          (S, layerCombine r₀ p0.2 (layerRest r₀ I))) =
        ((-1 : L') ^ belowLayerCount r₀ I) • ExtMod.eps j₀ (e.symm y_slice) := by
      ext ⟨M0, Ir⟩
      have hM0 : M0 = ∅ := Subsingleton.elim M0 ∅
      subst hM0
      simp only [TowerMod.eps_apply, ExtMod.eps_apply, Pi.smul_apply, smul_eq_mul]
      have hmem : (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) ∈ layerCombine r₀ Ir (layerRest r₀ I) ↔ j₀ ∈ Ir := by
        rw [layerCombine, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        refine ⟨?_, fun hj => Or.inl ⟨j₀, hj, rfl⟩⟩
        rintro (⟨l, hl, heq⟩ | ⟨_, hne⟩)
        · cases eq_of_heq (Sigma.ext_iff.mp heq).2; exact hl
        · exact absurd rfl hne
      by_cases hj : j₀ ∈ Ir
      · have hj' : (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) ∈ layerCombine r₀ Ir (layerRest r₀ I) := hmem.mpr hj
        rw [ite_eq_left hj', ite_eq_left hj]
        have hcomb_er : (layerCombine r₀ Ir (layerRest r₀ I)).erase ⟨r₀, j₀⟩ =
            layerCombine r₀ (Ir.erase j₀) (layerRest r₀ I) := by
          ext e₀
          simp only [layerCombine, Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨hne_e, (⟨i', hi', rfl⟩ | ⟨hmem, hr⟩)⟩
            · exact Or.inl ⟨i', ⟨fun h => hne_e (by subst h; rfl), hi'⟩, rfl⟩
            · exact Or.inr ⟨hmem, hr⟩
          · rintro (⟨i', ⟨hni, hi'⟩, rfl⟩ | ⟨hmem, hr⟩)
            · exact ⟨fun h => hni (eq_of_heq (Sigma.ext_iff.mp h).2), Or.inl ⟨i', hi', rfl⟩⟩
            · exact ⟨fun h => hr (congrArg Sigma.fst h), Or.inr ⟨hmem, hr⟩⟩
        rw [hcomb_er, extSign_layer_eq_fin,
            layerSlice_layerCombine, layerSlice_layerCombine,
            belowLayerCount_layerCombine,
            layerRest_layerCombine r₀ (Ir.erase j₀) (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2)]
        have hbelow : (layerRest r₀ I |>.filter (fun e => e.1 ≠ r₀ ∧ e.1 < r₀)).card =
            belowLayerCount r₀ I := by
          unfold belowLayerCount layerRest
          congr 1; ext e; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, ne_of_lt h.2⟩, ne_of_lt h.2, h.2⟩⟩
        rw [hbelow, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        change ((-1 : L') ^ belowLayerCount r₀ I) * (ExtMod.extSign j₀ Ir : L') * e.symm y_slice (∅, Ir.erase j₀) =
          ((-1 : L') ^ belowLayerCount r₀ I) * ((ExtMod.extSign j₀ Ir : L') * e.symm y_slice (∅, Ir.erase j₀))
        ring
      · have hj' : (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) ∉ layerCombine r₀ Ir (layerRest r₀ I) := fun h => hj (hmem.mp h)
        simp only [hj', hj, ↓reduceIte, mul_zero]
    change e (fun p0 => TowerMod.eps ⟨r₀, j₀⟩
        (fun q => e.symm (fun p0' => y (q.1, layerCombine r₀ p0'.2 (layerRest r₀ q.2)))
          (∅, layerSlice r₀ q.2))
        (S, layerCombine r₀ p0.2 (layerRest r₀ I))) (∅, layerSlice r₀ I) = _
    rw [hlhs, map_smul, Pi.smul_apply, smul_eq_mul]
    let a₀ : Fin (N r₀) → SqZeroAlg L' 0 := fun k => if k = j₀ then 1 else 0
    have hconj := he_conj a₀ 0 y_slice
    have hgL : genDiff a₀ (0 : Fin (N r₀) → SqZeroAlg L' 0) (e.symm y_slice) = ExtMod.eps j₀ (e.symm y_slice) := by
      rw [genDiff_apply, Finset.sum_eq_single j₀]
      · simp only [a₀, ↓reduceIte, Pi.zero_apply, ExtMod.mulA_one, ExtMod.mulA_zero_left, add_zero]
      · intro k _ hk
        simp only [a₀, hk, ↓reduceIte, Pi.zero_apply, ExtMod.mulA_zero_left, add_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hgR : genDiff (fun k => ∑ j, M k j • a₀ j) 0 y_slice =
        ∑ i₀ : Fin (N r₀), M i₀ j₀ • ExtMod.eps i₀ y_slice := by
      rw [genDiff_apply]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      simp only [Pi.zero_apply, ExtMod.mulA_zero_left, add_zero]
      rw [Finset.sum_eq_single j₀]
      · simp only [a₀, ↓reduceIte, ExtMod.mulA_smul_left, ExtMod.mulA_one]
      · intro j _ hj; simp only [a₀, hj, ↓reduceIte, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hzero : (fun k : Fin (N r₀) => ∑ j : Fin (N r₀), M⁻¹ j k • (0 : Fin (N r₀) → SqZeroAlg L' 0) j) = 0 := by
      ext1 k; simp
    rw [hgL, hzero, hgR] at hconj
    rw [hconj, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, TowerMod.eps_apply, ExtMod.eps_apply]
    have hmem : (⟨r₀, i₀⟩ : LayerIdx (k + 1) N) ∈ I ↔ i₀ ∈ layerSlice r₀ I := by simp [layerSlice]
    by_cases hi : i₀ ∈ layerSlice r₀ I
    · have hi' := hmem.mpr hi
      rw [ite_eq_left hi', ite_eq_left hi]
      dsimp only [y_slice]
      rw [← layerSlice_erase, ← layerRest_erase_layer, layerCombine_slice_rest]
      rw [extSign_layer_eq_fin, belowLayerCount]
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    · have hi' : (⟨r₀, i₀⟩ : LayerIdx (k + 1) N) ∉ I := fun h => hi (hmem.mp h)
      rw [ite_eq_right hi', ite_eq_right hi, mul_zero, mul_zero]
  have hiota_conj : ∀ (j₀ : Fin (N r₀)) (y : TowerMod L' m (k + 1) N),
      Φ (TowerMod.iota ⟨r₀, j₀⟩ (Φ.symm y)) =
        ∑ i₀ : Fin (N r₀), M⁻¹ j₀ i₀ • TowerMod.iota ⟨r₀, i₀⟩ y := by
    intro j₀ y
    ext ⟨S, I⟩
    rw [Finset.sum_apply]
    let y_slice : ExtMod L' 0 (N r₀) := fun p0 => y (S, layerCombine r₀ p0.2 (layerRest r₀ I))
    have hlhs : (fun p0 : Finset (Fin 0) × Finset (Fin (N r₀)) =>
        TowerMod.iota ⟨r₀, j₀⟩
          (fun q => e.symm (fun p0' => y (q.1, layerCombine r₀ p0'.2 (layerRest r₀ q.2)))
            (∅, layerSlice r₀ q.2))
          (S, layerCombine r₀ p0.2 (layerRest r₀ I))) =
        ((-1 : L') ^ belowLayerCount r₀ I) • ExtMod.iota j₀ (e.symm y_slice) := by
      ext ⟨M0, Ir⟩
      have hM0 : M0 = ∅ := Subsingleton.elim M0 ∅
      subst hM0
      simp only [TowerMod.iota_apply, ExtMod.iota_apply, Pi.smul_apply, smul_eq_mul]
      have hmem : (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) ∈ layerCombine r₀ Ir (layerRest r₀ I) ↔ j₀ ∈ Ir := by
        rw [layerCombine, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        refine ⟨?_, fun hj => Or.inl ⟨j₀, hj, rfl⟩⟩
        rintro (⟨l, hl, heq⟩ | ⟨_, hne⟩)
        · cases eq_of_heq (Sigma.ext_iff.mp heq).2; exact hl
        · exact absurd rfl hne
      by_cases hj : j₀ ∉ Ir
      · have hj' : (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) ∉ layerCombine r₀ Ir (layerRest r₀ I) := fun h => hj (hmem.mp h)
        rw [ite_eq_left hj', ite_eq_left hj]
        have hcomb_ins : insert (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) (layerCombine r₀ Ir (layerRest r₀ I)) =
            layerCombine r₀ (insert j₀ Ir) (layerRest r₀ I) := by
          ext e₀
          simp only [layerCombine, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨i', hi', rfl⟩ | ⟨hmem, hr⟩)
            · exact Or.inl ⟨j₀, Or.inl rfl, rfl⟩
            · exact Or.inl ⟨i', Or.inr hi', rfl⟩
            · exact Or.inr ⟨hmem, hr⟩
          · rintro (⟨i', rfl | hi'', rfl⟩ | ⟨hmem, hr⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨i', hi'', rfl⟩)
            · exact Or.inr (Or.inr ⟨hmem, hr⟩)
        rw [hcomb_ins, extSign_layer_eq_fin,
            layerSlice_layerCombine, layerSlice_layerCombine,
            belowLayerCount_layerCombine,
            layerRest_layerCombine r₀ (insert j₀ Ir) (Irest := layerRest r₀ I) (fun _ he => (Finset.mem_filter.mp he).2)]
        have hbelow : (layerRest r₀ I |>.filter (fun e => e.1 ≠ r₀ ∧ e.1 < r₀)).card =
            belowLayerCount r₀ I := by
          unfold belowLayerCount layerRest
          congr 1; ext e; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, ne_of_lt h.2⟩, ne_of_lt h.2, h.2⟩⟩
        rw [hbelow, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        change ((-1 : L') ^ belowLayerCount r₀ I) * (ExtMod.extSign j₀ Ir : L') * e.symm y_slice (∅, insert j₀ Ir) =
          ((-1 : L') ^ belowLayerCount r₀ I) * ((ExtMod.extSign j₀ Ir : L') * e.symm y_slice (∅, insert j₀ Ir))
        ring
      · have hj' : (⟨r₀, j₀⟩ : LayerIdx (k + 1) N) ∈ layerCombine r₀ Ir (layerRest r₀ I) :=
          hmem.mpr (not_not.mp hj)
        simp only [hj', hj, not_true_eq_false, ↓reduceIte, mul_zero]
    change e (fun p0 => TowerMod.iota ⟨r₀, j₀⟩
        (fun q => e.symm (fun p0' => y (q.1, layerCombine r₀ p0'.2 (layerRest r₀ q.2)))
          (∅, layerSlice r₀ q.2))
        (S, layerCombine r₀ p0.2 (layerRest r₀ I))) (∅, layerSlice r₀ I) = _
    rw [hlhs, map_smul, Pi.smul_apply, smul_eq_mul]
    let b₀ : Fin (N r₀) → SqZeroAlg L' 0 := fun k => if k = j₀ then 1 else 0
    have hconj := he_conj 0 b₀ y_slice
    have hgL : genDiff (0 : Fin (N r₀) → SqZeroAlg L' 0) b₀ (e.symm y_slice) = ExtMod.iota j₀ (e.symm y_slice) := by
      rw [genDiff_apply, Finset.sum_eq_single j₀]
      · simp only [b₀, ↓reduceIte, Pi.zero_apply, ExtMod.mulA_zero_left, ExtMod.mulA_one, zero_add]
      · intro k _ hk
        simp only [b₀, hk, ↓reduceIte, Pi.zero_apply, ExtMod.mulA_zero_left, add_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hgR : genDiff 0 (fun k => ∑ j, M⁻¹ j k • b₀ j) y_slice =
        ∑ i₀ : Fin (N r₀), M⁻¹ j₀ i₀ • ExtMod.iota i₀ y_slice := by
      rw [genDiff_apply]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      simp only [Pi.zero_apply, ExtMod.mulA_zero_left, zero_add]
      rw [Finset.sum_eq_single j₀]
      · simp only [b₀, ↓reduceIte, ExtMod.mulA_smul_left, ExtMod.mulA_one]
      · intro j _ hj; simp only [b₀, hj, ↓reduceIte, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hzero : (fun k : Fin (N r₀) => ∑ j : Fin (N r₀), M k j • (0 : Fin (N r₀) → SqZeroAlg L' 0) j) = 0 := by
      ext1 k; simp
    rw [hgL, hzero, hgR] at hconj
    rw [hconj, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, TowerMod.iota_apply, ExtMod.iota_apply]
    have hmem : (⟨r₀, i₀⟩ : LayerIdx (k + 1) N) ∈ I ↔ i₀ ∈ layerSlice r₀ I := by simp [layerSlice]
    by_cases hi : i₀ ∉ layerSlice r₀ I
    · have hi' : (⟨r₀, i₀⟩ : LayerIdx (k + 1) N) ∉ I := fun h => hi (hmem.mp h)
      rw [ite_eq_left hi', ite_eq_left hi]
      dsimp only [y_slice]
      rw [← layerSlice_insert, ← layerRest_insert_layer, layerCombine_slice_rest]
      rw [extSign_layer_eq_fin, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    · have hi' : ¬((⟨r₀, i₀⟩ : LayerIdx (k + 1) N) ∉ I) := fun h => hi (fun hi_mem => h (hmem.mpr hi_mem))
      rw [ite_eq_right hi', ite_eq_right hi, mul_zero, mul_zero]
  rw [genTowerDiff_apply, map_add, map_sum, map_sum, genTowerDiff_apply]
  congr 1
  · have hsplit_lhs : ∑ eIdx : LayerIdx (k + 1) N,
        Φ (TowerMod.mulA (a eIdx) (TowerMod.eps eIdx (Φ.symm x))) =
        ∑ eIdx ∈ Finset.univ.filter (fun eIdx : LayerIdx (k + 1) N => eIdx.1 = r₀),
          Φ (TowerMod.mulA (a eIdx) (TowerMod.eps eIdx (Φ.symm x))) +
        ∑ eIdx ∈ Finset.univ.filter (fun eIdx : LayerIdx (k + 1) N => eIdx.1 ≠ r₀),
          Φ (TowerMod.mulA (a eIdx) (TowerMod.eps eIdx (Φ.symm x))) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (LayerIdx (k + 1) N)) (fun eIdx => eIdx.1 = r₀)
        (f := fun eIdx => Φ (TowerMod.mulA (a eIdx) (TowerMod.eps eIdx (Φ.symm x))))).symm
    have hsplit_rhs : ∑ eIdx : LayerIdx (k + 1) N,
        TowerMod.mulA (if hr : eIdx.1 = r₀ then ∑ j : Fin (N r₀), M ⟨eIdx.2.1, hr ▸ eIdx.2.2⟩ j • a ⟨r₀, j⟩ else a eIdx)
          (TowerMod.eps eIdx x) =
        ∑ eIdx ∈ Finset.univ.filter (fun eIdx : LayerIdx (k + 1) N => eIdx.1 = r₀),
          TowerMod.mulA (if hr : eIdx.1 = r₀ then ∑ j : Fin (N r₀), M ⟨eIdx.2.1, hr ▸ eIdx.2.2⟩ j • a ⟨r₀, j⟩ else a eIdx)
            (TowerMod.eps eIdx x) +
        ∑ eIdx ∈ Finset.univ.filter (fun eIdx : LayerIdx (k + 1) N => eIdx.1 ≠ r₀),
          TowerMod.mulA (if hr : eIdx.1 = r₀ then ∑ j : Fin (N r₀), M ⟨eIdx.2.1, hr ▸ eIdx.2.2⟩ j • a ⟨r₀, j⟩ else a eIdx)
            (TowerMod.eps eIdx x) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (LayerIdx (k + 1) N)) (fun eIdx => eIdx.1 = r₀)
        (f := fun eIdx => TowerMod.mulA (if hr : eIdx.1 = r₀ then ∑ j : Fin (N r₀), M ⟨eIdx.2.1, hr ▸ eIdx.2.2⟩ j • a ⟨r₀, j⟩ else a eIdx)
          (TowerMod.eps eIdx x))).symm
    rw [hsplit_lhs, hsplit_rhs]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hsum_eq (f : LayerIdx (k + 1) N → TowerMod L' m (k + 1) N) :
          (∑ eIdx ∈ Finset.univ.filter (fun eIdx : LayerIdx (k + 1) N => eIdx.1 = r₀), f eIdx) =
            ∑ j : Fin (N r₀), f ⟨r₀, j⟩ := by
        refine Finset.sum_bij (fun e he => (Finset.mem_filter.mp he).2 ▸ e.2)
          (fun _ _ => Finset.mem_univ _)
          (fun ⟨r₁, j₁⟩ h₁ ⟨r₂, j₂⟩ h₂ heq => by
            have hr₁ : r₁ = r₀ := (Finset.mem_filter.mp h₁).2
            have hr₂ : r₂ = r₀ := (Finset.mem_filter.mp h₂).2
            subst hr₁ hr₂; dsimp at heq; subst heq; rfl)
          (fun j _ => ⟨⟨r₀, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun ⟨r, j⟩ h => by
            have hr : r = r₀ := (Finset.mem_filter.mp h).2
            subst hr; rfl)
      rw [hsum_eq (fun eIdx => Φ (TowerMod.mulA (a eIdx) (TowerMod.eps eIdx (Φ.symm x)))),
          hsum_eq (fun eIdx => TowerMod.mulA
            (if hr : eIdx.1 = r₀ then ∑ j : Fin (N r₀), M ⟨eIdx.2.1, hr ▸ eIdx.2.2⟩ j • a ⟨r₀, j⟩ else a eIdx)
            (TowerMod.eps eIdx x))]
      have hΦ_mulA : ∀ g y, Φ (TowerMod.mulA g y) = TowerMod.mulA g (Φ y) :=
        fun g y => liftLayerEquiv_mulA r₀ e g y
      simp_rw [hΦ_mulA, heps_conj, mulA_sum_right, TowerMod.mulA_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hcond
      · simp_rw [mulA_sum_left, TowerMod.mulA_smul_left]
      · exact absurd trivial hcond
    · refine Finset.sum_congr rfl fun eIdx heIdx => ?_
      have hne : eIdx.1 ≠ r₀ := (Finset.mem_filter.mp heIdx).2
      have hΦ_mulA : ∀ g y, Φ (TowerMod.mulA g y) = TowerMod.mulA g (Φ y) :=
        fun g y => liftLayerEquiv_mulA r₀ e g y
      have hΦ_eps : TowerMod.eps eIdx (Φ.symm x) = Φ.symm (TowerMod.eps eIdx x) := by
        calc TowerMod.eps eIdx (Φ.symm x)
            = Φ.symm (Φ (TowerMod.eps eIdx (Φ.symm x))) := (Φ.symm_apply_apply _).symm
          _ = Φ.symm (TowerMod.eps eIdx (Φ (Φ.symm x))) := congrArg Φ.symm (liftLayerEquiv_eps_ne r₀ e he_wt hne _)
          _ = Φ.symm (TowerMod.eps eIdx x) := by rw [Φ.apply_symm_apply]
      rw [hΦ_mulA, hΦ_eps, Φ.apply_symm_apply]
      split_ifs with hcond
      · exact absurd hcond hne
      · rfl
  · by_cases hr : Fin.last k = r₀
    · subst hr
      have hΦ_mulA : ∀ g y, Φ (TowerMod.mulA g y) = TowerMod.mulA g (Φ y) :=
        fun g y => liftLayerEquiv_mulA (Fin.last k) e g y
      simp_rw [hΦ_mulA, hiota_conj, mulA_sum_right, TowerMod.mulA_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hcond
      · simp_rw [mulA_sum_left, TowerMod.mulA_smul_left]
      · exact absurd trivial hcond
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hΦ_mulA : ∀ g y, Φ (TowerMod.mulA g y) = TowerMod.mulA g (Φ y) :=
        fun g y => liftLayerEquiv_mulA r₀ e g y
      rw [hΦ_mulA, show liftLayerEquiv r₀ e (TowerMod.iota ⟨Fin.last k, i⟩ ((liftLayerEquiv r₀ e).symm x)) =
          TowerMod.iota ⟨Fin.last k, i⟩ x from by
        change Φ (TowerMod.iota ⟨Fin.last k, i⟩ (Φ.symm x)) = _
        rw [liftLayerEquiv_iota_ne r₀ e he_wt hr, Φ.apply_symm_apply]]
      split_ifs
      rfl

private lemma genTowerDiff_congr {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {a₁ a₂ : LayerIdx (k + 1) N → SqZeroAlg L' m}
    {b₁ b₂ : Fin (N (Fin.last k)) → SqZeroAlg L' m}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (x : TowerMod L' m (k + 1) N) :
    genTowerDiff a₁ b₁ x = genTowerDiff a₂ b₂ x := by
  subst ha hb; rfl

private lemma top_layer_inv_sum_cast {k m : ℕ} {N : Fin (k + 1) → ℕ}
    (M : ∀ r : Fin (k + 1), Matrix (Fin (N r)) (Fin (N r)) L')
    (r₁ r₂ : Fin (k + 1)) (hr : r₁ = r₂) (i : Fin (N r₁)) (b : Fin (N r₁) → SqZeroAlg L' m) :
    (∑ j : Fin (N r₂), (M r₂)⁻¹ j ⟨i.1, hr ▸ i.2⟩ • b ⟨j.1, hr.symm ▸ j.2⟩) =
      ∑ j : Fin (N r₁), (M r₁)⁻¹ j i • b j := by
  subst hr; rfl

/-- Multi-layer matrix conjugation over ALL layers `r = 0 .. k` in order. -/
lemma exists_all_layers_basis_change_conj {p k m : ℕ} {N : Fin (k + 1) → ℕ}
    (M : ∀ r : Fin (k + 1), Matrix (Fin (N r)) (Fin (N r)) L') (hM : ∀ r, (M r).det ≠ 0) :
    ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ (a : LayerIdx (k + 1) N → SqZeroAlg L' m) (b : Fin (N (Fin.last k)) → SqZeroAlg L' m) x,
        Φ (genTowerDiff a b (Φ.symm x)) =
          genTowerDiff
            (fun e => ∑ j : Fin (N e.1), M e.1 e.2 j • a ⟨e.1, j⟩)
            (fun i => ∑ j : Fin (N (Fin.last k)), (M (Fin.last k))⁻¹ j i • b j) x) := by
  have hind : ∀ s (hs : s ≤ k + 1),
      ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
        (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
        (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
        (∀ a b x, Φ (genTowerDiff a b (Φ.symm x)) =
          genTowerDiff
            (fun e => if e.1.1 < s then ∑ j, M e.1 e.2 j • a ⟨e.1, j⟩ else a e)
            (fun i => if (Fin.last k : Fin (k + 1)).1 < s then
              ∑ j, (M (Fin.last k))⁻¹ j i • b j else b i) x) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨LinearEquiv.refl L' _, fun _ _ h => h, fun _ _ h => h, fun a b x => by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨Φ₁, h1_wt, h1_inv, h1_conj⟩ := ih (Nat.le_of_succ_le hs)
      let r₀ : Fin (k + 1) := ⟨s, hs⟩
      obtain ⟨Φ₂, h2_wt, h2_inv, h2_conj⟩ := exists_single_layer_basis_change_conj (p := p) (m := m) r₀ (M r₀) (hM r₀)
      refine ⟨Φ₁.trans Φ₂,
        fun h x hx => h2_wt h _ (h1_wt h x hx),
        fun h y hy => h1_inv h _ (h2_inv h y hy), fun a b x => ?_⟩
      let a₁ : LayerIdx (k + 1) N → SqZeroAlg L' m := fun e =>
        if e.1.1 < s then ∑ j : Fin (N e.1), M e.1 e.2 j • a ⟨e.1, j⟩ else a e
      let b₁ : Fin (N (Fin.last k)) → SqZeroAlg L' m := fun i =>
        if (Fin.last k : Fin (k + 1)).1 < s then
          ∑ j : Fin (N (Fin.last k)), (M (Fin.last k))⁻¹ j i • b j else b i
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, h1_conj a b (Φ₂.symm x)]
      change Φ₂ (genTowerDiff a₁ b₁ (Φ₂.symm x)) = _
      rw [h2_conj a₁ b₁ x]
      refine genTowerDiff_congr ?_ ?_ x
      · funext ⟨r, i⟩
        by_cases hreq : r = r₀
        · have hnot : ¬(r₀.1 < s) := by dsimp [r₀]; omega
          have hlt : r₀.1 < s + 1 := by dsimp [r₀]; omega
          rcases hreq with rfl
          dsimp only
          split_ifs with hcond
          · have ha_eq : ∀ j : Fin (N r₀), a₁ ⟨r₀, j⟩ = a ⟨r₀, j⟩ := fun j => by
              dsimp only [a₁]; rw [ite_eq_right hnot]
            simp_rw [ha_eq]
          · exact absurd rfl hcond
        · have hne : r.1 ≠ s := fun h => hreq (Fin.ext h)
          dsimp only [a₁]
          split_ifs <;> first | rfl | omega
      · funext i
        by_cases hreq : Fin.last k = r₀
        · have hnot : ¬((Fin.last k : Fin (k + 1)).1 < s) := by rw [hreq]; dsimp [r₀]; omega
          have hlt : (Fin.last k : Fin (k + 1)).1 < s + 1 := by rw [hreq]; dsimp [r₀]; omega
          split_ifs
          have hb_eq : ∀ j : Fin (N r₀), b₁ ⟨j.1, hreq.symm ▸ j.2⟩ = b ⟨j.1, hreq.symm ▸ j.2⟩ := fun j => by
            dsimp only [b₁]; rw [ite_eq_right hnot]
          simp_rw [hb_eq]
          exact top_layer_inv_sum_cast M (Fin.last k) r₀ hreq i b
        · have hne : (Fin.last k : Fin (k + 1)).1 ≠ s := fun h => hreq (Fin.ext h)
          dsimp only [b₁]
          split_ifs <;> first | rfl | omega
  obtain ⟨Φ, hwt, hinv, hconj⟩ := hind (k + 1) le_rfl
  refine ⟨Φ, hwt, hinv, fun a b x => ?_⟩
  rw [hconj]
  refine genTowerDiff_congr ?_ ?_ x
  · funext e; simp only [e.1.2, ↓reduceIte]
  · funext i; simp only [(Fin.last k).2, ↓reduceIte]

end LiftBasisChange

/-! ### Common algebraic helpers for multi-step fiber conjugation -/

section ConjHelpers

private lemma mulA_neg_left {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}
    (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    TowerMod.mulA (-a) x = -TowerMod.mulA a x := by
  have h := TowerMod.mulA_add_left a (-a) x
  rw [add_neg_cancel, TowerMod.mulA_zero_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma mulA_neg_right {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}
    (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    TowerMod.mulA a (-x) = -TowerMod.mulA a x :=
  map_neg (TowerMod.mulALin a) x

private lemma mulA_sub_right {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}
    (a : SqZeroAlg R m) (x y : TowerMod R m k N) :
    TowerMod.mulA a (x - y) = TowerMod.mulA a x - TowerMod.mulA a y :=
  map_sub (TowerMod.mulALin a) x y

private lemma isHomog_coeff_empty_of_pos {R : Type*} [CommRing R] {m d : ℕ}
    {a : SqZeroAlg R m} (hd : 0 < d) (ha : a.IsHomog d) : a.coeff ∅ = 0 :=
  ha ∅ (by simp; omega)

private lemma pow_char_eq_zero_of_isHomog_pos {R : Type*} [CommRing R] {m d p : ℕ}
    [CharP R p] (hp : p.Prime) (hd : 0 < d) {a : SqZeroAlg R m} (ha : a.IsHomog d) :
    a ^ p = 0 :=
  pow_char_eq_zero_of_coeff_empty_eq_zero hp (isHomog_coeff_empty_of_pos hd ha)

private lemma geom_sum_sub_pow {R : Type*} [CommRing R] (x y : R) :
    ∀ n : ℕ, (x - y) * ∑ b ∈ Finset.range (n + 1), x ^ b * y ^ (n - b) =
      x ^ (n + 1) - y ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      have ih := geom_sum_sub_pow x y n
      have hsplit : ∑ b ∈ Finset.range (n + 2), x ^ b * y ^ (n + 1 - b) =
          (∑ b ∈ Finset.range (n + 1), x ^ b * y ^ (n - b)) * y + x ^ (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [show n + 1 - b = (n - b) + 1 by omega, pow_succ]
        ring
      rw [hsplit, mul_add, ← mul_assoc, ih]
      ring

private lemma frob_pow_add_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    (r : ℕ) (x y : R) : (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r) := by
  have _ : Fact p.Prime := ⟨hp⟩
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, add_pow_char]

private lemma frob_pow_sum {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    (r : ℕ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ r) = ∑ i ∈ s, (f i) ^ (p ^ r) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero _ hp.ne_zero)]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, frob_pow_add_pow hp, ih]

private lemma isTWeight_mulA_eps_zero {p k m : ℕ}
    {N : Fin (k + 1) → ℕ} (hp : 2 ≤ p)
    {e₁ : LayerIdx (k + 1) N} {e₂ : LayerIdx (k + 1) N} (hle : e₂.1 ≤ e₁.1)
    {w : SqZeroAlg L' m} (hw : w.IsHomog (p ^ (e₁.1 : ℕ) - p ^ (e₂.1 : ℕ)))
    {h : ℤ} {x : TowerMod L' m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k h (TowerMod.mulA w (TowerMod.iota e₂ (TowerMod.eps e₁ x))) := by
  have hpow_le : p ^ (e₂.1 : ℕ) ≤ p ^ (e₁.1 : ℕ) :=
    Nat.pow_le_pow_right (by omega) hle
  have hstep := (((hx.eps e₁).iota e₂).mulA hw)
  have heq :
      h + ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e₁.1 : ℕ) : ℤ)) -
          ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e₂.1 : ℕ) : ℤ)) +
          2 * ((p ^ (e₁.1 : ℕ) - p ^ (e₂.1 : ℕ) : ℕ) : ℤ) = h := by
    rw [Nat.cast_sub hpow_le]
    push_cast
    ring
  rwa [heq] at hstep

private lemma sqZeroAlg_charP {R : Type*} [CommRing R] {m p : ℕ} [CharP R p] :
    CharP (SqZeroAlg R m) p :=
  ⟨fun n => by
    constructor
    · intro h
      have h1 : (algebraMap R (SqZeroAlg R m) (n : R)) = 0 := by
        simpa [map_natCast] using h
      have h2 : ((n : R) • (1 : SqZeroAlg R m)).coeff ∅ = 0 := by
        rw [← Algebra.algebraMap_eq_smul_one, h1, SqZeroAlg.zero_coeff]
      rw [SqZeroAlg.smul_coeff, SqZeroAlg.one_coeff, ite_eq_left rfl, mul_one] at h2
      exact (CharP.cast_eq_zero_iff R p n).mp h2
    · intro h
      have h0 : ((n : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr h
      rw [← map_natCast (algebraMap R (SqZeroAlg R m)), h0, map_zero]⟩

private lemma sqZeroAlg_isHomog_sub {R : Type*} [CommRing R] {m d : ℕ}
    {a b : SqZeroAlg R m} (ha : a.IsHomog d) (hb : b.IsHomog d) :
    (a - b).IsHomog d := fun S hS => by
  rw [sub_eq_add_neg]
  exact (ha.add (fun T hT => by simp [hb T hT])) S hS

private lemma sqZeroAlg_isHomog_neg {R : Type*} [CommRing R] {m d : ℕ}
    {a : SqZeroAlg R m} (ha : a.IsHomog d) :
    (-a).IsHomog d := fun S hS => by
  simp [ha S hS]

private lemma sqZeroAlg_sum_list {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}
    (L : List (SqZeroAlg R m)) (x : TowerMod R m k N) :
    TowerMod.mulA L.sum x = (L.map fun a => TowerMod.mulA a x).sum := by
  induction L with
  | nil => simp [TowerMod.mulA_zero_left]
  | cons a L ih => simp [TowerMod.mulA_add_left, ih]

private lemma list_sum_map_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (f : α → M) : ∀ (l : List α), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: l, hnd => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      have ha' : a ∉ l.toFinset := by simpa using ha
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha',
        list_sum_map_nodup f l htl]

private lemma list_finRange_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [list_sum_map_nodup f _ (List.nodup_finRange n)]
  congr 1; ext i; simp

private lemma list_sum_flatMap {α β M : Type*} [AddCommMonoid M]
    (g : α → List β) (f : β → M) :
    ∀ (l : List α), ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, List.map_append, List.sum_append, list_sum_flatMap g f l]

private lemma dite_pos {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by
  split_ifs
  rfl

private lemma dite_neg {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if hp : P then a hp else b hp) = b h := by
  split_ifs
  rfl

end ConjHelpers

/-! ### Step 1: Koszul elimination on top layer (`towerIotaIotaEquiv`) -/

section IotaIota

/-- Operator `I - H • ι_{last, i} ∘ ι_{last, j}` on `TowerMod L' m (k + 1) N`. -/
def towerIotaIotaOp {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i j : Fin (N (Fin.last k))) (H : SqZeroAlg L' m) :
    TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
  LinearMap.id -
    TowerMod.mulALin H ∘ₗ TowerMod.iota ⟨Fin.last k, i⟩ ∘ₗ TowerMod.iota ⟨Fin.last k, j⟩

lemma towerIotaIotaOp_apply {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i j : Fin (N (Fin.last k))) (H : SqZeroAlg L' m) (x : TowerMod L' m (k + 1) N) :
    towerIotaIotaOp i j H x =
      x - TowerMod.mulA H (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩ x)) := rfl

lemma towerIotaIotaOp_sq_term {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i j : Fin (N (Fin.last k))) (H₁ H₂ : SqZeroAlg L' m) (x : TowerMod L' m (k + 1) N) :
    TowerMod.mulA H₁ (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩
      (TowerMod.mulA H₂ (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩ x))))) = 0 := by
  rw [TowerMod.iota_mulA, TowerMod.iota_mulA, ← TowerMod.mulA_mul]
  have hanti : TowerMod.iota ⟨Fin.last k, j⟩ (TowerMod.iota ⟨Fin.last k, i⟩
      (TowerMod.iota ⟨Fin.last k, j⟩ x)) =
      -TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩
        (TowerMod.iota ⟨Fin.last k, j⟩ x)) :=
    eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm _ _ _)
  simp only [hanti, TowerMod.iota_self, map_zero, neg_zero, TowerMod.mulA_zero_right]

/-- Invertible Koszul `ι_i ι_j` conjugation equivalence on `TowerMod L' m (k + 1) N`. -/
def towerIotaIotaEquiv {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i j : Fin (N (Fin.last k))) (H : SqZeroAlg L' m) :
    TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N where
  toLinearMap := towerIotaIotaOp i j H
  invFun := towerIotaIotaOp i j (-H)
  left_inv x := by
    simp only [LinearMap.toFun_eq_coe, towerIotaIotaOp_apply, mulA_neg_left, sub_neg_eq_add,
      map_sub, towerIotaIotaOp_sq_term]
    abel
  right_inv x := by
    simp only [LinearMap.toFun_eq_coe, towerIotaIotaOp_apply, mulA_neg_left, sub_neg_eq_add,
      map_add, towerIotaIotaOp_sq_term]
    abel

lemma towerIotaIotaEquiv_isTWeight {p m k : ℕ} {N : Fin (k + 1) → ℕ} (hp : 2 ≤ p)
    (i j : Fin (N (Fin.last k))) {H : SqZeroAlg L' m} (hH : H.IsHomog ((p - 2) * p ^ k))
    {h : ℤ} {x : TowerMod L' m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k h (towerIotaIotaEquiv i j H x) := by
  change IsTWeight p k h (x - TowerMod.mulA H (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩ x)))
  refine hx.sub ?_
  have hstep := (((hx.iota ⟨Fin.last k, j⟩).iota ⟨Fin.last k, i⟩).mulA hH)
  have heq :
      h - ((p ^ (k + 1) : ℤ) - 2 * ((p ^ ((⟨Fin.last k, j⟩ : LayerIdx (k + 1) N).1 : ℕ) : ℕ) : ℤ)) -
          ((p ^ (k + 1) : ℤ) - 2 * ((p ^ ((⟨Fin.last k, i⟩ : LayerIdx (k + 1) N).1 : ℕ) : ℕ) : ℤ)) +
          2 * (((p - 2) * p ^ k : ℕ) : ℤ) = h := by
    dsimp only
    rw [Fin.val_last, Nat.cast_mul, Nat.cast_sub hp]
    push_cast
    rw [pow_succ']
    ring
  exact heq ▸ hstep

lemma towerIotaIota_conj_eps_ne {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i j : Fin (N (Fin.last k))) (H : SqZeroAlg L' m)
    {e : LayerIdx (k + 1) N} (hi : e ≠ ⟨Fin.last k, i⟩) (hj : e ≠ ⟨Fin.last k, j⟩)
    (x : TowerMod L' m (k + 1) N) :
    towerIotaIotaOp i j H (TowerMod.eps e (towerIotaIotaOp i j (-H) x)) = TowerMod.eps e x := by
  let T : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    TowerMod.mulALin H ∘ₗ TowerMod.iota ⟨Fin.last k, i⟩ ∘ₗ TowerMod.iota ⟨Fin.last k, j⟩
  have hT_comm : ∀ y, TowerMod.eps e (T y) = T (TowerMod.eps e y) := by
    intro y
    simp only [T, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA]
    have h1 : TowerMod.eps e (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩ y)) =
        -TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.eps e (TowerMod.iota ⟨Fin.last k, j⟩ y)) := by
      have hh := TowerMod.eps_iota_anticomm e ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩ y)
      rw [ite_eq_right hi] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have h2 : TowerMod.eps e (TowerMod.iota ⟨Fin.last k, j⟩ y) =
        -TowerMod.iota ⟨Fin.last k, j⟩ (TowerMod.eps e y) := by
      have hh := TowerMod.eps_iota_anticomm e ⟨Fin.last k, j⟩ y
      rw [ite_eq_right hj] at hh
      exact eq_neg_of_add_eq_zero_left hh
    rw [h1, h2, map_neg, neg_neg]
  have hT_sq : ∀ y, T (T y) = 0 := towerIotaIotaOp_sq_term i j H H
  calc towerIotaIotaOp i j H (TowerMod.eps e (towerIotaIotaOp i j (-H) x))
      = TowerMod.eps e (x + T x) - T (TowerMod.eps e (x + T x)) := by
          simp only [towerIotaIotaOp_apply, mulA_neg_left, sub_neg_eq_add]; rfl
    _ = (TowerMod.eps e x + T (TowerMod.eps e x)) - (T (TowerMod.eps e x) + T (T (TowerMod.eps e x))) := by
          rw [map_add, map_add, hT_comm]
    _ = TowerMod.eps e x := by rw [hT_sq, add_zero, add_sub_cancel_right]

lemma towerIotaIota_conj_eps_i {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {i j : Fin (N (Fin.last k))} (hij : i ≠ j) (H : SqZeroAlg L' m)
    (x : TowerMod L' m (k + 1) N) :
    towerIotaIotaOp i j H (TowerMod.eps ⟨Fin.last k, i⟩ (towerIotaIotaOp i j (-H) x)) =
      TowerMod.eps ⟨Fin.last k, i⟩ x + TowerMod.mulA H (TowerMod.iota ⟨Fin.last k, j⟩ x) := by
  let ei : LayerIdx (k + 1) N := ⟨Fin.last k, i⟩
  let ej : LayerIdx (k + 1) N := ⟨Fin.last k, j⟩
  have hij_layer : ei ≠ ej := fun h => hij (eq_of_heq (Sigma.ext_iff.mp h).2)
  let T : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    TowerMod.mulALin H ∘ₗ TowerMod.iota ei ∘ₗ TowerMod.iota ej
  have hT_sq : T (TowerMod.eps ei (T x)) = 0 := by
    simp only [T, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA,
      TowerMod.iota_mulA, ← TowerMod.mulA_mul]
    have h1 : TowerMod.iota ej (TowerMod.eps ei (TowerMod.iota ej x)) =
        -TowerMod.eps ei (TowerMod.iota ej (TowerMod.iota ej x)) := by
      have hh := TowerMod.eps_iota_anticomm ei ej (TowerMod.iota ej x)
      rw [ite_eq_right hij_layer] at hh
      exact eq_neg_of_add_eq_zero_right hh
    have h2 : TowerMod.iota ej (TowerMod.eps ei (TowerMod.iota ei (TowerMod.iota ej x))) =
        -TowerMod.eps ei (TowerMod.iota ej (TowerMod.iota ei (TowerMod.iota ej x))) := by
      have hh := TowerMod.eps_iota_anticomm ei ej (TowerMod.iota ei (TowerMod.iota ej x))
      rw [ite_eq_right hij_layer] at hh
      exact eq_neg_of_add_eq_zero_right hh
    have h3 : TowerMod.iota ej (TowerMod.iota ei (TowerMod.iota ej x)) = 0 := by
      have hh : TowerMod.iota ej (TowerMod.iota ei (TowerMod.iota ej x)) =
          -TowerMod.iota ei (TowerMod.iota ej (TowerMod.iota ej x)) :=
        eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm ej ei (TowerMod.iota ej x))
      rw [hh, TowerMod.iota_self, map_zero, neg_zero]
    simp only [h2, h3, map_zero, neg_zero, TowerMod.mulA_zero_right]
  have hcomm : TowerMod.eps ei (T x) - T (TowerMod.eps ei x) =
      TowerMod.mulA H (TowerMod.iota ej x) := by
    simp only [T, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA]
    have hji : TowerMod.iota ej (TowerMod.eps ei x) = -TowerMod.eps ei (TowerMod.iota ej x) := by
      have hh := TowerMod.eps_iota_anticomm ei ej x
      rw [ite_eq_right hij_layer] at hh
      exact eq_neg_of_add_eq_zero_right hh
    rw [hji, map_neg, mulA_neg_right, sub_neg_eq_add, ← TowerMod.mulA_add_right]
    have hsum := TowerMod.eps_iota_anticomm ei ei (TowerMod.iota ej x)
    rw [ite_eq_left rfl] at hsum
    rw [hsum]
  calc towerIotaIotaOp i j H (TowerMod.eps ei (towerIotaIotaOp i j (-H) x))
      = TowerMod.eps ei (x + T x) - T (TowerMod.eps ei (x + T x)) := by
          simp only [towerIotaIotaOp_apply, mulA_neg_left, sub_neg_eq_add]; rfl
    _ = TowerMod.eps ei x + (TowerMod.eps ei (T x) - T (TowerMod.eps ei x)) - T (TowerMod.eps ei (T x)) := by
          rw [map_add, map_add]; abel
    _ = TowerMod.eps ei x + TowerMod.mulA H (TowerMod.iota ej x) := by
          rw [hcomm, hT_sq, sub_zero]

lemma towerIotaIota_conj_eps_j {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {i j : Fin (N (Fin.last k))} (hij : i ≠ j) (H : SqZeroAlg L' m)
    (x : TowerMod L' m (k + 1) N) :
    towerIotaIotaOp i j H (TowerMod.eps ⟨Fin.last k, j⟩ (towerIotaIotaOp i j (-H) x)) =
      TowerMod.eps ⟨Fin.last k, j⟩ x - TowerMod.mulA H (TowerMod.iota ⟨Fin.last k, i⟩ x) := by
  have heq : ∀ K y, towerIotaIotaOp i j K y = towerIotaIotaOp j i (-K) y := fun K y => by
    simp only [towerIotaIotaOp_apply]
    have hanti : TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, j⟩ y) =
        -TowerMod.iota ⟨Fin.last k, j⟩ (TowerMod.iota ⟨Fin.last k, i⟩ y) :=
      eq_neg_of_add_eq_zero_left
        (@TowerMod.iota_anticomm L' _ m (k + 1) N ⟨Fin.last k, i⟩ ⟨Fin.last k, j⟩ y)
    rw [mulA_neg_left, hanti, mulA_neg_right]
  rw [heq H]
  have heq2 : towerIotaIotaOp i j (-H) x = towerIotaIotaOp j i (- -H) x := heq (-H) x
  rw [heq2, towerIotaIota_conj_eps_i hij.symm (-H) x, mulA_neg_left, sub_eq_add_neg]

lemma towerIotaIota_conj_iota {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i j l : Fin (N (Fin.last k))) (H : SqZeroAlg L' m)
    (x : TowerMod L' m (k + 1) N) :
    towerIotaIotaOp i j H (TowerMod.iota ⟨Fin.last k, l⟩ (towerIotaIotaOp i j (-H) x)) =
      TowerMod.iota ⟨Fin.last k, l⟩ x := by
  let T : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    TowerMod.mulALin H ∘ₗ TowerMod.iota ⟨Fin.last k, i⟩ ∘ₗ TowerMod.iota ⟨Fin.last k, j⟩
  have hT_comm : ∀ y, TowerMod.iota ⟨Fin.last k, l⟩ (T y) = T (TowerMod.iota ⟨Fin.last k, l⟩ y) := by
    intro y
    simp only [T, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.iota_mulA]
    have h1 : TowerMod.iota ⟨Fin.last k, l⟩ (TowerMod.iota ⟨Fin.last k, i⟩
        (TowerMod.iota ⟨Fin.last k, j⟩ y)) =
        -TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.iota ⟨Fin.last k, l⟩
          (TowerMod.iota ⟨Fin.last k, j⟩ y)) :=
      eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm ⟨Fin.last k, l⟩ ⟨Fin.last k, i⟩ _)
    have h2 : TowerMod.iota ⟨Fin.last k, l⟩ (TowerMod.iota ⟨Fin.last k, j⟩ y) =
        -TowerMod.iota ⟨Fin.last k, j⟩ (TowerMod.iota ⟨Fin.last k, l⟩ y) :=
      eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm ⟨Fin.last k, l⟩ ⟨Fin.last k, j⟩ y)
    rw [h1, h2, map_neg, neg_neg]
  have hT_sq : ∀ y, T (T y) = 0 := towerIotaIotaOp_sq_term i j H H
  calc towerIotaIotaOp i j H (TowerMod.iota ⟨Fin.last k, l⟩ (towerIotaIotaOp i j (-H) x))
      = TowerMod.iota ⟨Fin.last k, l⟩ (x + T x) - T (TowerMod.iota ⟨Fin.last k, l⟩ (x + T x)) := by
          simp only [towerIotaIotaOp_apply, mulA_neg_left, sub_neg_eq_add]; rfl
    _ = (TowerMod.iota ⟨Fin.last k, l⟩ x + T (TowerMod.iota ⟨Fin.last k, l⟩ x)) -
        (T (TowerMod.iota ⟨Fin.last k, l⟩ x) + T (T (TowerMod.iota ⟨Fin.last k, l⟩ x))) := by
          rw [map_add, map_add, hT_comm]
    _ = TowerMod.iota ⟨Fin.last k, l⟩ x := by rw [hT_sq, add_zero, add_sub_cancel_right]

lemma towerIotaIotaEquiv_conj_genTowerDiff {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {i j : Fin (N (Fin.last k))} (hij : i ≠ j) (H : SqZeroAlg L' m)
    (a : LayerIdx (k + 1) N → SqZeroAlg L' m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg L' m)
    (x : TowerMod L' m (k + 1) N) :
    towerIotaIotaEquiv i j H (genTowerDiff a b ((towerIotaIotaEquiv i j H).symm x)) =
      genTowerDiff a (fun l => b l +
        (if l = j then H * a ⟨Fin.last k, i⟩ else 0) -
        (if l = i then H * a ⟨Fin.last k, j⟩ else 0)) x := by
  change towerIotaIotaOp i j H (genTowerDiff a b (towerIotaIotaOp i j (-H) x)) = _
  rw [genTowerDiff_apply, genTowerDiff_apply, map_add, map_sum, map_sum]
  have hΦ_mulA : ∀ g y, towerIotaIotaOp i j H (TowerMod.mulA g y) =
      TowerMod.mulA g (towerIotaIotaOp i j H y) := by
    intro g y
    simp only [towerIotaIotaOp_apply, mulA_sub_right, TowerMod.iota_mulA, ← TowerMod.mulA_mul,
      mul_comm g H]
  have h_eps_sum :
      ∑ e : LayerIdx (k + 1) N,
        towerIotaIotaOp i j H (TowerMod.mulA (a e) (TowerMod.eps e (towerIotaIotaOp i j (-H) x))) =
      (∑ e : LayerIdx (k + 1) N, TowerMod.mulA (a e) (TowerMod.eps e x)) +
        TowerMod.mulA (H * a ⟨Fin.last k, i⟩) (TowerMod.iota ⟨Fin.last k, j⟩ x) -
        TowerMod.mulA (H * a ⟨Fin.last k, j⟩) (TowerMod.iota ⟨Fin.last k, i⟩ x) := by
    have hsplit : ∀ e : LayerIdx (k + 1) N,
        towerIotaIotaOp i j H (TowerMod.mulA (a e) (TowerMod.eps e (towerIotaIotaOp i j (-H) x))) =
          TowerMod.mulA (a e) (TowerMod.eps e x) +
          (if e = ⟨Fin.last k, i⟩ then
            TowerMod.mulA (H * a ⟨Fin.last k, i⟩) (TowerMod.iota ⟨Fin.last k, j⟩ x) else 0) -
          (if e = ⟨Fin.last k, j⟩ then
            TowerMod.mulA (H * a ⟨Fin.last k, j⟩) (TowerMod.iota ⟨Fin.last k, i⟩ x) else 0) := by
      intro e
      rw [hΦ_mulA]
      by_cases hi : e = ⟨Fin.last k, i⟩
      · subst hi
        have hij_layer : (⟨Fin.last k, i⟩ : LayerIdx (k + 1) N) ≠ ⟨Fin.last k, j⟩ :=
          fun h => hij (eq_of_heq (Sigma.ext_iff.mp h).2)
        rw [towerIotaIota_conj_eps_i hij H x, TowerMod.mulA_add_right, ← TowerMod.mulA_mul,
          mul_comm (a _) H, ite_eq_left rfl, ite_eq_right hij_layer, sub_zero]
      · by_cases hj : e = ⟨Fin.last k, j⟩
        · subst hj
          rw [towerIotaIota_conj_eps_j hij H x, mulA_sub_right, ← TowerMod.mulA_mul,
            mul_comm (a _) H, ite_eq_right hi, ite_eq_left rfl, add_zero]
        · rw [towerIotaIota_conj_eps_ne i j H hi hj x, ite_eq_right hi, ite_eq_right hj,
            add_zero, sub_zero]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_iota_sum :
      ∑ l : Fin (N (Fin.last k)),
        towerIotaIotaOp i j H (TowerMod.mulA (b l) (TowerMod.iota ⟨Fin.last k, l⟩ (towerIotaIotaOp i j (-H) x))) =
      ∑ l : Fin (N (Fin.last k)), TowerMod.mulA (b l) (TowerMod.iota ⟨Fin.last k, l⟩ x) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hΦ_mulA, towerIotaIota_conj_iota]
  rw [h_eps_sum, h_iota_sum]
  have h_rhs_iota :
      ∑ l : Fin (N (Fin.last k)),
        TowerMod.mulA (b l + (if l = j then H * a ⟨Fin.last k, i⟩ else 0) -
          (if l = i then H * a ⟨Fin.last k, j⟩ else 0)) (TowerMod.iota ⟨Fin.last k, l⟩ x) =
      (∑ l : Fin (N (Fin.last k)), TowerMod.mulA (b l) (TowerMod.iota ⟨Fin.last k, l⟩ x)) +
        TowerMod.mulA (H * a ⟨Fin.last k, i⟩) (TowerMod.iota ⟨Fin.last k, j⟩ x) -
        TowerMod.mulA (H * a ⟨Fin.last k, j⟩) (TowerMod.iota ⟨Fin.last k, i⟩ x) := by
    have hsplit : ∀ l : Fin (N (Fin.last k)),
        TowerMod.mulA (b l + (if l = j then H * a ⟨Fin.last k, i⟩ else 0) -
          (if l = i then H * a ⟨Fin.last k, j⟩ else 0)) (TowerMod.iota ⟨Fin.last k, l⟩ x) =
          TowerMod.mulA (b l) (TowerMod.iota ⟨Fin.last k, l⟩ x) +
          (if l = j then TowerMod.mulA (H * a ⟨Fin.last k, i⟩) (TowerMod.iota ⟨Fin.last k, j⟩ x) else 0) -
          (if l = i then TowerMod.mulA (H * a ⟨Fin.last k, j⟩) (TowerMod.iota ⟨Fin.last k, i⟩ x) else 0) := by
      intro l
      rw [sub_eq_add_neg, TowerMod.mulA_add_left, TowerMod.mulA_add_left, mulA_neg_left, ← sub_eq_add_neg]
      congr 1
      · congr 1
        split_ifs with hlj
        · subst hlj; rfl
        · exact TowerMod.mulA_zero_left _
      · split_ifs with hli
        · subst hli; rfl
        · exact TowerMod.mulA_zero_left _
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h_rhs_iota]
  abel

lemma exists_towerIotaIota_list_conj {p k m : ℕ} {N : Fin (k + 1) → ℕ} (hp : 2 ≤ p)
    (L : List (Fin (N (Fin.last k)) × Fin (N (Fin.last k)) × SqZeroAlg L' m))
    (hL : ∀ q ∈ L, q.1 ≠ q.2.1 ∧ q.2.2.IsHomog ((p - 2) * p ^ k)) :
    ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ (a : LayerIdx (k + 1) N → SqZeroAlg L' m) (b : Fin (N (Fin.last k)) → SqZeroAlg L' m) x,
        Φ (genTowerDiff a b (Φ.symm x)) =
          genTowerDiff a (fun l => b l +
            (L.map fun q =>
              (if l = q.2.1 then q.2.2 * a ⟨Fin.last k, q.1⟩ else 0) -
              (if l = q.1 then q.2.2 * a ⟨Fin.last k, q.2.1⟩ else 0)).sum) x) := by
  induction L with
  | nil =>
    refine ⟨LinearEquiv.refl L' _, fun _ _ h => h, fun _ _ h => h, fun a b x => by simp⟩
  | cons hd tl ih =>
    obtain ⟨ihΦ, ih_wt, ih_inv, ih_conj⟩ :=
      ih (fun q hq => hL q (List.mem_cons_of_mem hd hq))
    obtain ⟨h_ne, h_hom⟩ := hL hd (List.mem_cons_self ..)
    let Φ₁ := towerIotaIotaEquiv (m := m) (k := k) (N := N) hd.1 hd.2.1 hd.2.2
    refine ⟨ihΦ.trans Φ₁,
      fun h x hx => towerIotaIotaEquiv_isTWeight hp hd.1 hd.2.1 h_hom (ih_wt h x hx),
      fun h y hy => by
        refine ih_inv h _ ?_
        have h_neg : (-hd.2.2).IsHomog ((p - 2) * p ^ k) := h_hom.neg
        exact towerIotaIotaEquiv_isTWeight hp hd.1 hd.2.1 h_neg hy,
      fun a b x => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, ih_conj a b (Φ₁.symm x),
        towerIotaIotaEquiv_conj_genTowerDiff h_ne hd.2.2]
    refine genTowerDiff_congr rfl ?_ x
    funext l
    simp only [List.map_cons, List.sum_cons]
    ring

end IotaIota

/-! ### Step 2 & Step 4: Lower-to-upper cleaning (`towerEpsIotaEquiv`) -/

section EpsIota

/-- Operator `I + w • ι_{e₂} ∘ ε_{e₁}` on `TowerMod L' m (k + 1) N`. -/
def towerEpsIotaOp {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (e₁ e₂ : LayerIdx (k + 1) N) (w : SqZeroAlg L' m) :
    TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
  LinearMap.id + TowerMod.mulALin w ∘ₗ TowerMod.iota e₂ ∘ₗ TowerMod.eps e₁

lemma towerEpsIotaOp_apply {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (e₁ e₂ : LayerIdx (k + 1) N) (w : SqZeroAlg L' m) (x : TowerMod L' m (k + 1) N) :
    towerEpsIotaOp e₁ e₂ w x = x + TowerMod.mulA w (TowerMod.iota e₂ (TowerMod.eps e₁ x)) := rfl

lemma towerEpsIotaOp_sq_term {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {e₁ e₂ : LayerIdx (k + 1) N} (hne : e₁ ≠ e₂) (w₁ w₂ : SqZeroAlg L' m)
    (x : TowerMod L' m (k + 1) N) :
    TowerMod.mulA w₁ (TowerMod.iota e₂ (TowerMod.eps e₁
      (TowerMod.mulA w₂ (TowerMod.iota e₂ (TowerMod.eps e₁ x))))) = 0 := by
  rw [TowerMod.eps_mulA, TowerMod.iota_mulA, ← TowerMod.mulA_mul]
  have hanti : TowerMod.eps e₁ (TowerMod.iota e₂ (TowerMod.eps e₁ x)) =
      -TowerMod.iota e₂ (TowerMod.eps e₁ (TowerMod.eps e₁ x)) := by
    have h := TowerMod.eps_iota_anticomm e₁ e₂ (TowerMod.eps e₁ x)
    rw [ite_eq_right hne] at h
    exact eq_neg_of_add_eq_zero_left h
  simp only [hanti, TowerMod.eps_self, map_zero, neg_zero, TowerMod.mulA_zero_right]

/-- Invertible `I + w • ι_{e₂} ∘ ε_{e₁}` conjugation equivalence for `e₁ ≠ e₂`. -/
def towerEpsIotaEquiv {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {e₁ e₂ : LayerIdx (k + 1) N} (hne : e₁ ≠ e₂) (w : SqZeroAlg L' m) :
    TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N where
  toLinearMap := towerEpsIotaOp e₁ e₂ w
  invFun := towerEpsIotaOp e₁ e₂ (-w)
  left_inv x := by
    simp only [LinearMap.toFun_eq_coe, towerEpsIotaOp_apply, mulA_neg_left, ← sub_eq_add_neg,
      map_add, towerEpsIotaOp_sq_term hne]
    abel
  right_inv x := by
    simp only [LinearMap.toFun_eq_coe, towerEpsIotaOp_apply, mulA_neg_left, ← sub_eq_add_neg,
      map_sub, towerEpsIotaOp_sq_term hne]
    abel

lemma towerEpsIotaEquiv_isTWeight {p m k : ℕ} {N : Fin (k + 1) → ℕ} (hp : 2 ≤ p)
    {e₁ e₂ : LayerIdx (k + 1) N} (hne : e₁ ≠ e₂) (hle : e₂.1 ≤ e₁.1)
    {w : SqZeroAlg L' m} (hw : w.IsHomog (p ^ (e₁.1 : ℕ) - p ^ (e₂.1 : ℕ)))
    {h : ℤ} {x : TowerMod L' m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k h (towerEpsIotaEquiv hne w x) :=
  hx.add (isTWeight_mulA_eps_zero hp hle hw hx)

lemma towerEpsIotaEquiv_conj_genTowerDiff {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (hrk_pos : 0 < N (Fin.last k))
    {e₁ e₂ : LayerIdx (k + 1) N} (hne : e₁ ≠ e₂)
    (he₁_top : e₁ ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    (_he₂_top : e₂ ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    (w : SqZeroAlg L' m)
    (a : LayerIdx (k + 1) N → SqZeroAlg L' m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg L' m)
    (hb : ∀ i ≠ ⟨0, hrk_pos⟩, b i = 0)
    (x : TowerMod L' m (k + 1) N) :
    towerEpsIotaEquiv hne w (genTowerDiff a b ((towerEpsIotaEquiv hne w).symm x)) =
      genTowerDiff (fun e => if e = e₁ then a e₁ - w * a e₂ else a e) b x := by
  let Z : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    TowerMod.mulALin w ∘ₗ TowerMod.iota e₂ ∘ₗ TowerMod.eps e₁
  have h_comm_mulA : ∀ g y, Z (TowerMod.mulA g y) = TowerMod.mulA g (Z y) := by
    intro g y
    simp only [Z, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA, TowerMod.iota_mulA,
      ← TowerMod.mulA_mul, mul_comm g w]
  have hZ_eps_sq : ∀ e y, Z (TowerMod.eps e (Z y)) = 0 := by
    intro e y
    simp only [Z, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA,
      TowerMod.iota_mulA, ← TowerMod.mulA_mul]
    have hanti1 : TowerMod.eps e₁ (TowerMod.eps e (TowerMod.iota e₂ (TowerMod.eps e₁ y))) =
        -TowerMod.eps e (TowerMod.eps e₁ (TowerMod.iota e₂ (TowerMod.eps e₁ y))) :=
      eq_neg_of_add_eq_zero_left (TowerMod.eps_anticomm _ _ _)
    have hanti2 : TowerMod.eps e₁ (TowerMod.iota e₂ (TowerMod.eps e₁ y)) =
        -TowerMod.iota e₂ (TowerMod.eps e₁ (TowerMod.eps e₁ y)) := by
      have hh := TowerMod.eps_iota_anticomm e₁ e₂ (TowerMod.eps e₁ y)
      rw [ite_eq_right hne] at hh
      exact eq_neg_of_add_eq_zero_left hh
    rw [hanti1, hanti2, TowerMod.eps_self]
    simp only [map_zero, neg_zero, TowerMod.mulA_zero_right]
  have hZ_iota_sq : ∀ y, Z (TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (Z y)) = 0 := by
    intro y
    simp only [Z, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA,
      TowerMod.iota_mulA, ← TowerMod.mulA_mul]
    have hanti1 : TowerMod.eps e₁ (TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
        (TowerMod.iota e₂ (TowerMod.eps e₁ y))) =
        -TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (TowerMod.eps e₁ (TowerMod.iota e₂ (TowerMod.eps e₁ y))) := by
      have hh := TowerMod.eps_iota_anticomm e₁ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
        (TowerMod.iota e₂ (TowerMod.eps e₁ y))
      rw [ite_eq_right he₁_top] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have hanti2 : TowerMod.eps e₁ (TowerMod.iota e₂ (TowerMod.eps e₁ y)) =
        -TowerMod.iota e₂ (TowerMod.eps e₁ (TowerMod.eps e₁ y)) := by
      have hh := TowerMod.eps_iota_anticomm e₁ e₂ (TowerMod.eps e₁ y)
      rw [ite_eq_right hne] at hh
      exact eq_neg_of_add_eq_zero_left hh
    rw [hanti1, hanti2, TowerMod.eps_self]
    simp only [map_zero, neg_zero, TowerMod.mulA_zero_right]
  have hZ_eps_ne : ∀ e, e ≠ e₂ → Z (TowerMod.eps e x) = TowerMod.eps e (Z x) := by
    intro e he2
    simp only [Z, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA]
    have h1 : TowerMod.eps e₁ (TowerMod.eps e x) = -TowerMod.eps e (TowerMod.eps e₁ x) :=
      eq_neg_of_add_eq_zero_left (TowerMod.eps_anticomm e₁ e x)
    have h2 : TowerMod.iota e₂ (TowerMod.eps e (TowerMod.eps e₁ x)) =
        -TowerMod.eps e (TowerMod.iota e₂ (TowerMod.eps e₁ x)) := by
      have hh := TowerMod.eps_iota_anticomm e e₂ (TowerMod.eps e₁ x)
      rw [ite_eq_right he2] at hh
      exact eq_neg_of_add_eq_zero_right hh
    rw [h1, map_neg, h2, neg_neg]
  have hZ_eps_e2 : Z (TowerMod.eps e₂ x) - TowerMod.eps e₂ (Z x) = -TowerMod.mulA w (TowerMod.eps e₁ x) := by
    simp only [Z, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA]
    have h1 : TowerMod.eps e₁ (TowerMod.eps e₂ x) = -TowerMod.eps e₂ (TowerMod.eps e₁ x) :=
      eq_neg_of_add_eq_zero_left (TowerMod.eps_anticomm e₁ e₂ x)
    rw [h1, map_neg, mulA_neg_right, sub_eq_add_neg, ← neg_add, ← TowerMod.mulA_add_right]
    have h2 := TowerMod.eps_iota_anticomm e₂ e₂ (TowerMod.eps e₁ x)
    rw [ite_eq_left rfl, add_comm (TowerMod.eps e₂ _)] at h2
    rw [h2]
  have hZ_iota_0 : Z (TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ x) =
      TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (Z x) := by
    simp only [Z, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.iota_mulA]
    have h1 : TowerMod.eps e₁ (TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ x) =
        -TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (TowerMod.eps e₁ x) := by
      have hh := TowerMod.eps_iota_anticomm e₁ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ x
      rw [ite_eq_right he₁_top] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have h2 : TowerMod.iota e₂ (TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (TowerMod.eps e₁ x)) =
        -TowerMod.iota ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (TowerMod.iota e₂ (TowerMod.eps e₁ x)) :=
      eq_neg_of_add_eq_zero_left
        (TowerMod.iota_anticomm e₂ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ (TowerMod.eps e₁ x))
    rw [h1, map_neg, h2, neg_neg]
  have hinv_eq : (towerEpsIotaEquiv hne w).symm x = x - Z x := by
    rw [towerEpsIotaEquiv]; change towerEpsIotaOp e₁ e₂ (-w) x = _;
    rw [towerEpsIotaOp_apply, mulA_neg_left, ← sub_eq_add_neg]; rfl
  have hfwd_eq : ∀ y, towerEpsIotaEquiv hne w y = y + Z y := fun _ => rfl
  rw [hinv_eq, hfwd_eq]
  change (genTowerDiff a b (x - Z x) + Z (genTowerDiff a b (x - Z x))) =
    genTowerDiff (fun e => if e = e₁ then a e₁ - w * a e₂ else a e) b x
  have hZ_D_Z : Z (genTowerDiff a b (Z x)) = 0 := by
    rw [genTowerDiff_apply, map_add, map_sum, map_sum]
    have h1 : ∑ e : LayerIdx (k + 1) N,
        Z (TowerMod.mulA (a e) (TowerMod.eps e (Z x))) = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [h_comm_mulA, hZ_eps_sq, TowerMod.mulA_zero_right]
    have h2 : ∑ i : Fin (N (Fin.last k)),
        Z (TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ (Z x))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = ⟨0, hrk_pos⟩
      · subst hi; rw [h_comm_mulA, hZ_iota_sq, TowerMod.mulA_zero_right]
      · rw [hb i hi, TowerMod.mulA_zero_left, map_zero]
    rw [h1, h2, add_zero]
  have h_comm_sum :
      (∑ e : LayerIdx (k + 1) N, Z (TowerMod.mulA (a e) (TowerMod.eps e x))) -
      (∑ e : LayerIdx (k + 1) N, TowerMod.mulA (a e) (TowerMod.eps e (Z x))) =
      -TowerMod.mulA (w * a e₂) (TowerMod.eps e₁ x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e₂]
    · rw [h_comm_mulA, ← mulA_sub_right, hZ_eps_e2, mulA_neg_right, ← TowerMod.mulA_mul, mul_comm w]
    · intro e _ he
      rw [h_comm_mulA, hZ_eps_ne e he, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ e₂) hnot
  have h_iota_comm_sum :
      (∑ i : Fin (N (Fin.last k)), Z (TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x))) -
      (∑ i : Fin (N (Fin.last k)), TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ (Z x))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = ⟨0, hrk_pos⟩
    · subst hi; rw [h_comm_mulA, hZ_iota_0, sub_self]
    · simp only [hb i hi, TowerMod.mulA_zero_left, map_zero, sub_self]
  rw [map_sub, map_sub, hZ_D_Z, sub_zero, genTowerDiff_apply, genTowerDiff_apply,
    map_add, map_sum, map_sum]
  calc (∑ e, TowerMod.mulA (a e) (TowerMod.eps e x) + ∑ i, TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x)) -
        (∑ e, TowerMod.mulA (a e) (TowerMod.eps e (Z x)) + ∑ i, TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ (Z x))) +
        (∑ e, Z (TowerMod.mulA (a e) (TowerMod.eps e x)) + ∑ i, Z (TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x)))
      = (∑ e, TowerMod.mulA (a e) (TowerMod.eps e x)) +
          ((∑ e, Z (TowerMod.mulA (a e) (TowerMod.eps e x))) - ∑ e, TowerMod.mulA (a e) (TowerMod.eps e (Z x))) +
          ((∑ i, TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x)) +
            ((∑ i, Z (TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x))) -
             ∑ i, TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ (Z x)))) := by abel
    _ = (∑ e, TowerMod.mulA (a e) (TowerMod.eps e x) - TowerMod.mulA (w * a e₂) (TowerMod.eps e₁ x)) +
          ∑ i, TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x) := by
          rw [h_comm_sum, h_iota_comm_sum, add_zero, sub_eq_add_neg]
    _ = genTowerDiff (fun e => if e = e₁ then a e₁ - w * a e₂ else a e) b x := by
          rw [genTowerDiff_apply]
          congr 1
          have hsplit : ∀ e : LayerIdx (k + 1) N,
              TowerMod.mulA (if e = e₁ then a e₁ - w * a e₂ else a e) (TowerMod.eps e x) =
              TowerMod.mulA (a e) (TowerMod.eps e x) -
                (if e = e₁ then TowerMod.mulA (w * a e₂) (TowerMod.eps e x) else 0) := by
            intro e
            by_cases he : e = e₁
            · subst he
              rw [ite_eq_left rfl, ite_eq_left rfl, sub_eq_add_neg, TowerMod.mulA_add_left,
                mulA_neg_left, ← sub_eq_add_neg]
            · rw [ite_eq_right he, ite_eq_right he, sub_zero]
          simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma exists_towerEpsIota_list_conj {p k m : ℕ} {N : Fin (k + 1) → ℕ} (hp : 2 ≤ p)
    (hrk_pos : 0 < N (Fin.last k)) (e₁ : LayerIdx (k + 1) N)
    (he₁_top : e₁ ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    (L : List (LayerIdx (k + 1) N × SqZeroAlg L' m))
    (hL : ∀ q ∈ L, q.1.1 < e₁.1 ∧ q.2.IsHomog (p ^ (e₁.1 : ℕ) - p ^ (q.1.1 : ℕ))) :
    ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ (a : LayerIdx (k + 1) N → SqZeroAlg L' m) (b : Fin (N (Fin.last k)) → SqZeroAlg L' m),
        (∀ i ≠ ⟨0, hrk_pos⟩, b i = 0) →
        ∀ x, Φ (genTowerDiff a b (Φ.symm x)) =
          genTowerDiff (fun e => if e = e₁ then
            a e₁ - (L.map fun q => q.2 * a q.1).sum else a e) b x) := by
  induction L with
  | nil =>
    refine ⟨LinearEquiv.refl L' _, fun _ _ h => h, fun _ _ h => h, fun a b _ x => ?_⟩
    refine genTowerDiff_congr (funext fun e => ?_) rfl x
    by_cases he : e = e₁ <;> simp [he]
  | cons hd tl ih =>
    obtain ⟨ihΦ, ih_wt, ih_inv, ih_conj⟩ :=
      ih (fun q hq => hL q (List.mem_cons_of_mem hd hq))
    obtain ⟨h_lt, h_hom⟩ := hL hd (List.mem_cons_self ..)
    have hne : e₁ ≠ hd.1 := fun h => ne_of_gt h_lt (congrArg Sigma.fst h)
    have hle : hd.1.1 ≤ e₁.1 := le_of_lt h_lt
    have he₂_top : hd.1 ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ := by
      intro h
      have h1 : (hd.1.1 : ℕ) = k := by rw [h]; exact Fin.val_last k
      have h2 : (e₁.1 : ℕ) ≤ k := Nat.le_of_lt_succ e₁.1.isLt
      have h3 : (hd.1.1 : ℕ) < e₁.1 := h_lt
      omega
    let Φ₁ := towerEpsIotaEquiv (m := m) (k := k) (N := N) hne hd.2
    refine ⟨ihΦ.trans Φ₁,
      fun h x hx => towerEpsIotaEquiv_isTWeight hp hne hle h_hom (ih_wt h x hx),
      fun h y hy => by
        refine ih_inv h _ ?_
        have h_neg : (-hd.2).IsHomog (p ^ (e₁.1 : ℕ) - p ^ (hd.1.1 : ℕ)) :=
          sqZeroAlg_isHomog_neg h_hom
        exact towerEpsIotaEquiv_isTWeight hp hne hle h_neg hy,
      fun a b hb x => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, ih_conj a b hb (Φ₁.symm x),
        towerEpsIotaEquiv_conj_genTowerDiff hrk_pos hne he₁_top he₂_top hd.2 _ b hb x]
    refine genTowerDiff_congr ?_ rfl x
    funext e
    by_cases he : e = e₁
    · subst he
      simp only [List.map_cons, List.sum_cons, ite_true, ite_eq_right hne.symm]
      abel
    · simp only [ite_eq_right he]

end EpsIota

/-! ### Step 3: Nilpotent multi-step conjugation (`psiStepEquiv`) -/

section PsiStep

/-- Nilpotent step operator `I + w • ι_{e_ν} ∘ (ε_{g₁} + S_ν • ι_{g₁})`. -/
def psiStepOp {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (g₁ e_ν : LayerIdx (k + 1) N) (w S_ν : SqZeroAlg L' m) :
    TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
  LinearMap.id + TowerMod.mulALin w ∘ₗ TowerMod.iota e_ν ∘ₗ
    (TowerMod.eps g₁ + TowerMod.mulALin S_ν ∘ₗ TowerMod.iota g₁)

lemma psiStepOp_apply {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (g₁ e_ν : LayerIdx (k + 1) N) (w S_ν : SqZeroAlg L' m) (x : TowerMod L' m (k + 1) N) :
    psiStepOp g₁ e_ν w S_ν x =
      x + TowerMod.mulA w (TowerMod.iota e_ν
        (TowerMod.eps g₁ x + TowerMod.mulA S_ν (TowerMod.iota g₁ x))) := rfl

lemma psiStepOp_sq_term {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {g₁ e_ν : LayerIdx (k + 1) N} (hne : e_ν ≠ g₁)
    (w₁ w₂ S_ν : SqZeroAlg L' m) (x : TowerMod L' m (k + 1) N) :
    let E : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
      TowerMod.eps g₁ + TowerMod.mulALin S_ν ∘ₗ TowerMod.iota g₁
    TowerMod.mulA w₁ (TowerMod.iota e_ν (E (TowerMod.mulA w₂ (TowerMod.iota e_ν (E x))))) = 0 := by
  intro E
  have hE_mulA : ∀ g y, E (TowerMod.mulA g y) = TowerMod.mulA g (E y) := by
    intro g y
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply,
      TowerMod.eps_mulA, TowerMod.iota_mulA, TowerMod.mulA_add_right, ← TowerMod.mulA_mul,
      mul_comm S_ν g]
  have hE_iota : ∀ y, E (TowerMod.iota e_ν y) = -TowerMod.iota e_ν (E y) := by
    intro y
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply]
    have h1 : TowerMod.eps g₁ (TowerMod.iota e_ν y) = -TowerMod.iota e_ν (TowerMod.eps g₁ y) := by
      have hh := TowerMod.eps_iota_anticomm g₁ e_ν y
      rw [ite_eq_right hne.symm] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have h2 := eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm g₁ e_ν y)
    rw [h1, h2, mulA_neg_right, ← TowerMod.iota_mulA, ← neg_add, ← map_add]
  rw [hE_mulA, TowerMod.iota_mulA, hE_iota]
  simp only [map_neg, TowerMod.iota_self, neg_zero, TowerMod.mulA_zero_right]

/-- Invertible Step-3 nilpotent conjugation `Ψ_ν = I + Y_ν`, inverse `I - Y_ν`. -/
def psiStepEquiv {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {g₁ e_ν : LayerIdx (k + 1) N} (hne : e_ν ≠ g₁) (w S_ν : SqZeroAlg L' m) :
    TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N where
  toLinearMap := psiStepOp g₁ e_ν w S_ν
  invFun := psiStepOp g₁ e_ν (-w) S_ν
  left_inv x := by
    simp only [LinearMap.toFun_eq_coe]
    let E : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
      TowerMod.eps g₁ + TowerMod.mulALin S_ν ∘ₗ TowerMod.iota g₁
    have hsq : TowerMod.mulA w (TowerMod.iota e_ν (E (TowerMod.mulA w (TowerMod.iota e_ν (E x))))) = 0 :=
      psiStepOp_sq_term hne w w S_ν x
    change psiStepOp g₁ e_ν (-w) S_ν (psiStepOp g₁ e_ν w S_ν x) = x
    rw [psiStepOp_apply, psiStepOp_apply, mulA_neg_left, ← sub_eq_add_neg]
    change (x + TowerMod.mulA w (TowerMod.iota e_ν (E x))) -
      TowerMod.mulA w (TowerMod.iota e_ν (E (x + TowerMod.mulA w (TowerMod.iota e_ν (E x))))) = x
    rw [map_add, map_add, TowerMod.mulA_add_right, hsq]
    abel
  right_inv x := by
    simp only [LinearMap.toFun_eq_coe]
    let E : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
      TowerMod.eps g₁ + TowerMod.mulALin S_ν ∘ₗ TowerMod.iota g₁
    have hsq : TowerMod.mulA w (TowerMod.iota e_ν (E (TowerMod.mulA w (TowerMod.iota e_ν (E x))))) = 0 :=
      psiStepOp_sq_term hne w w S_ν x
    change psiStepOp g₁ e_ν w S_ν (psiStepOp g₁ e_ν (-w) S_ν x) = x
    rw [psiStepOp_apply, psiStepOp_apply, mulA_neg_left, ← sub_eq_add_neg]
    change (x - TowerMod.mulA w (TowerMod.iota e_ν (E x))) +
      TowerMod.mulA w (TowerMod.iota e_ν (E (x - TowerMod.mulA w (TowerMod.iota e_ν (E x))))) = x
    rw [map_sub, map_sub, mulA_sub_right, hsq]
    abel

lemma psiStepEquiv_isTWeight {p m k : ℕ} {N : Fin (k + 1) → ℕ} (hp : 2 ≤ p)
    (hrk_pos : 0 < N (Fin.last k))
    {e_ν : LayerIdx (k + 1) N}
    (hle : e_ν.1 ≤ Fin.last k) (hne : e_ν ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    {w S_ν : SqZeroAlg L' m}
    (hw : w.IsHomog (p ^ k - p ^ (e_ν.1 : ℕ)))
    (hS : S_ν.IsHomog ((p - 2) * p ^ k))
    {h : ℤ} {x : TowerMod L' m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k h (psiStepEquiv hne w S_ν x) := by
  let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
  change IsTWeight p k h (x + TowerMod.mulA w (TowerMod.iota e_ν
    (TowerMod.eps g₁ x + TowerMod.mulA S_ν (TowerMod.iota g₁ x))))
  have hw' : w.IsHomog (p ^ ((g₁.1 : Fin (k + 1)) : ℕ) - p ^ (e_ν.1 : ℕ)) := by
    simpa [g₁, Fin.val_last] using hw
  refine hx.add ?_
  rw [map_add, TowerMod.mulA_add_right]
  refine IsTWeight.add (isTWeight_mulA_eps_zero hp hle hw' hx) ?_
  have hpow_le : p ^ (e_ν.1 : ℕ) ≤ p ^ k := Nat.pow_le_pow_right (by omega) hle
  have hg1_wt : ((g₁.1 : Fin (k + 1)) : ℕ) = k := Fin.val_last k
  have h1 := ((((hx.iota g₁).mulA hS).iota e_ν).mulA hw)
  have heq :
      h - ((p ^ (k + 1) : ℤ) - 2 * (p ^ (g₁.1 : ℕ) : ℤ)) +
          2 * (((p - 2) * p ^ k : ℕ) : ℤ) -
          ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e_ν.1 : ℕ) : ℤ)) +
          2 * ((p ^ k - p ^ (e_ν.1 : ℕ) : ℕ) : ℤ) = h := by
    rw [hg1_wt, Nat.cast_sub hpow_le]
    push_cast [hp]
    rw [pow_succ']
    ring
  rwa [heq] at h1

private lemma psiStep_comb_helper {G : Type*} [AddCommGroup G]
    (R₀ E₀ D₀ R₁ E₁ D₁ YR₀ YE₀ YD₀ YR₁ YE₁ YD₁ Qnew EpsQnew ΔQ ΔQp Res : G)
    (h1 : YR₀ - R₁ = 0)
    (h2 : YE₀ - E₁ = -ΔQ - ΔQp)
    (h3 : YD₀ - D₁ = Res)
    (h4 : YR₁ = 0)
    (h5 : YE₁ = Res)
    (h6 : YD₁ = 0)
    (h7 : D₀ - ΔQ - ΔQp = EpsQnew + Qnew) :
    ((R₀ + E₀ + D₀) - (R₁ + E₁ + D₁)) + ((YR₀ + YE₀ + YD₀) - (YR₁ + YE₁ + YD₁)) =
      R₀ + E₀ + EpsQnew + Qnew := by
  have hD₀ : D₀ = (EpsQnew + Qnew + ΔQp) + ΔQ := eq_add_of_sub_eq (eq_add_of_sub_eq h7)
  have hYR₀ : YR₀ = R₁ := sub_eq_zero.mp h1
  have hYE₀ : YE₀ = (-ΔQ - ΔQp) + E₁ := eq_add_of_sub_eq h2
  have hYD₀ : YD₀ = Res + D₁ := eq_add_of_sub_eq h3
  rw [hD₀, hYR₀, hYE₀, hYD₀, h4, h5, h6]
  abel

private lemma psiStepEquiv_conj_aux {p m k : ℕ}
    {N : Fin (k + 1) → ℕ} (hrk_pos : 0 < N (Fin.last k))
    {e_ν : LayerIdx (k + 1) N} (hne : e_ν ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    (w S_ν : SqZeroAlg L' m)
    (a : LayerIdx (k + 1) N → SqZeroAlg L' m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg L' m)
    (Qold Qnew : SqZeroAlg L' m)
    (ha_g1 : a ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ = Qold)
    (hb_0 : b ⟨0, hrk_pos⟩ = Qold ^ (p - 1))
    (hb_ne : ∀ i ≠ ⟨0, hrk_pos⟩, b i = 0)
    (hdiff : Qold - Qnew = a e_ν * w)
    (hQ_sub_pow : Qold ^ (p - 1) - Qnew ^ (p - 1) = a e_ν * w * S_ν)
    (h_res_zero : w * (Qold ^ (p - 1) + Qold * S_ν) - a e_ν * w * w * S_ν = 0)
    (x : TowerMod L' m (k + 1) N) :
    let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
    psiStepEquiv hne w S_ν (genTowerDiff a b ((psiStepEquiv hne w S_ν).symm x)) =
      genTowerDiff (Function.update a g₁ Qnew) (Function.update b ⟨0, hrk_pos⟩ (Qnew ^ (p - 1))) x := by
  intro g₁
  let E : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    TowerMod.eps g₁ + TowerMod.mulALin S_ν ∘ₗ TowerMod.iota g₁
  let Y : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    TowerMod.mulALin w ∘ₗ TowerMod.iota e_ν ∘ₗ E
  have hY_mulA : ∀ g y, Y (TowerMod.mulA g y) = TowerMod.mulA g (Y y) := by
    intro g y
    simp only [Y, E, LinearMap.comp_apply, LinearMap.add_apply, TowerMod.mulALin_apply,
      TowerMod.eps_mulA, TowerMod.iota_mulA, map_add, TowerMod.mulA_add_right]
    congr 1
    · rw [← TowerMod.mulA_mul, mul_comm w g, TowerMod.mulA_mul]
    · rw [← TowerMod.mulA_mul, ← TowerMod.mulA_mul, ← TowerMod.mulA_mul, ← TowerMod.mulA_mul]
      congr 1; ring
  have hE_mulA : ∀ g y, E (TowerMod.mulA g y) = TowerMod.mulA g (E y) := by
    intro g y
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply,
      TowerMod.eps_mulA, TowerMod.iota_mulA, TowerMod.mulA_add_right]
    congr 1
    rw [← TowerMod.mulA_mul, mul_comm S_ν g, TowerMod.mulA_mul]
  have hE_sq : ∀ y, E (E y) = TowerMod.mulA S_ν y := by
    intro y
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply,
      map_add, TowerMod.eps_mulA, TowerMod.iota_mulA, TowerMod.eps_self, TowerMod.iota_self,
      TowerMod.mulA_zero_right, zero_add, add_zero]
    rw [← TowerMod.mulA_add_right, add_comm (TowerMod.iota g₁ (TowerMod.eps g₁ y))]
    have hsum := TowerMod.eps_iota_anticomm g₁ g₁ y
    rw [ite_eq_left rfl] at hsum
    rw [hsum]
  have hE_eps_ne : ∀ e, e ≠ g₁ → ∀ y, E (TowerMod.eps e y) = -TowerMod.eps e (E y) := by
    intro e he y
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply]
    have h1 := eq_neg_of_add_eq_zero_left (TowerMod.eps_anticomm g₁ e y)
    have h2 : TowerMod.iota g₁ (TowerMod.eps e y) = -TowerMod.eps e (TowerMod.iota g₁ y) := by
      have hh := TowerMod.eps_iota_anticomm e g₁ y
      rw [ite_eq_right he] at hh
      exact eq_neg_of_add_eq_zero_right hh
    rw [h1, h2, mulA_neg_right, ← TowerMod.eps_mulA, ← neg_add, ← map_add]
  have hE_iota_eν : ∀ y, E (TowerMod.iota e_ν y) = -TowerMod.iota e_ν (E y) := by
    intro y
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply]
    have h1 : TowerMod.eps g₁ (TowerMod.iota e_ν y) = -TowerMod.iota e_ν (TowerMod.eps g₁ y) := by
      have hh := TowerMod.eps_iota_anticomm g₁ e_ν y
      rw [ite_eq_right hne.symm] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have h2 := eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm g₁ e_ν y)
    rw [h1, h2, mulA_neg_right, ← TowerMod.iota_mulA, ← neg_add, ← map_add]
  have hY_eps_ne : ∀ e, e ≠ e_ν → e ≠ g₁ → ∀ y, Y (TowerMod.eps e y) = TowerMod.eps e (Y y) := by
    intro e heν hg1 y
    simp only [Y, LinearMap.comp_apply, TowerMod.mulALin_apply]
    have h1 : TowerMod.iota e_ν (TowerMod.eps e (E y)) = -TowerMod.eps e (TowerMod.iota e_ν (E y)) := by
      have hh := TowerMod.eps_iota_anticomm e e_ν (E y)
      rw [ite_eq_right heν] at hh
      exact eq_neg_of_add_eq_zero_right hh
    rw [hE_eps_ne e hg1 y, map_neg, mulA_neg_right, h1, mulA_neg_right, neg_neg, TowerMod.eps_mulA]
  have hY_eps_sq_ne : ∀ e, e ≠ e_ν → e ≠ g₁ → Y (TowerMod.eps e (Y x)) = 0 := by
    intro e heν hg1
    rw [← hY_eps_ne e heν hg1 x]
    exact psiStepOp_sq_term hne w w S_ν _
  have hY_D_Q_sq :
      Y (TowerMod.mulA Qold (TowerMod.eps g₁ (Y x)) +
         TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ (Y x))) = 0 := by
    rw [map_add, hY_mulA, hY_mulA]
    have hdq : ∀ y, TowerMod.eps g₁ (Y y) = -TowerMod.mulA w (TowerMod.iota e_ν (TowerMod.eps g₁ (E y))) ∧
        TowerMod.iota g₁ (Y y) = -TowerMod.mulA w (TowerMod.iota e_ν (TowerMod.iota g₁ (E y))) := by
      intro y
      simp only [Y, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA, TowerMod.iota_mulA]
      constructor
      · have hh := TowerMod.eps_iota_anticomm g₁ e_ν (E y)
        rw [ite_eq_right hne.symm] at hh
        rw [eq_neg_of_add_eq_zero_left hh, mulA_neg_right]
      · rw [eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm g₁ e_ν (E y)), mulA_neg_right]
    obtain ⟨he1, hi1⟩ := hdq x
    have hkill : ∀ z : TowerMod L' m (k + 1) N, Y (TowerMod.mulA w (TowerMod.iota e_ν z)) = 0 := by
      intro z
      simp only [Y, LinearMap.comp_apply, TowerMod.mulALin_apply]
      rw [hE_mulA, hE_iota_eν, TowerMod.iota_mulA, map_neg, TowerMod.iota_self, neg_zero,
        TowerMod.mulA_zero_right, TowerMod.mulA_zero_right]
    rw [he1, hi1]
    simp only [map_neg, hkill, neg_zero, TowerMod.mulA_zero_right, add_zero]
  have hY_comm_eν : Y (TowerMod.eps e_ν x) - TowerMod.eps e_ν (Y x) = -TowerMod.mulA w (E x) := by
    simp only [Y, LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.eps_mulA]
    rw [hE_eps_ne e_ν hne x, map_neg, mulA_neg_right, sub_eq_add_neg, ← neg_add,
      ← TowerMod.mulA_add_right, add_comm (TowerMod.iota e_ν (TowerMod.eps e_ν (E x)))]
    have hsum := TowerMod.eps_iota_anticomm e_ν e_ν (E x)
    rw [ite_eq_left rfl] at hsum
    rw [hsum]
  have hY_sq_eν : Y (TowerMod.mulA (a e_ν) (TowerMod.eps e_ν (Y x))) =
      TowerMod.mulA (a e_ν * w * w * S_ν) (TowerMod.iota e_ν x) := by
    rw [hY_mulA]
    simp only [Y, LinearMap.comp_apply, TowerMod.mulALin_apply]
    rw [TowerMod.eps_mulA, hE_mulA, TowerMod.iota_mulA, hE_eps_ne e_ν hne _, hE_iota_eν,
      hE_sq, TowerMod.iota_mulA]
    simp only [map_neg, neg_neg]
    rw [← TowerMod.mulA_mul, ← TowerMod.mulA_mul, TowerMod.eps_mulA, TowerMod.iota_mulA,
      ← TowerMod.mulA_mul]
    have hstep : TowerMod.iota e_ν (TowerMod.eps e_ν (TowerMod.iota e_ν x)) = TowerMod.iota e_ν x := by
      have h2 := TowerMod.eps_iota_anticomm e_ν e_ν (TowerMod.iota e_ν x)
      rw [ite_eq_left rfl, TowerMod.iota_self, map_zero, zero_add] at h2
      exact h2
    rw [hstep]
  have hY_comm_DQ :
      (Y (TowerMod.mulA Qold (TowerMod.eps g₁ x) + TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ x))) -
      (TowerMod.mulA Qold (TowerMod.eps g₁ (Y x)) + TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ (Y x))) =
      TowerMod.mulA (a e_ν * w * w * S_ν) (TowerMod.iota e_ν x) := by
    let Dq : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
      TowerMod.mulALin Qold ∘ₗ TowerMod.eps g₁ + TowerMod.mulALin (Qold ^ (p - 1)) ∘ₗ TowerMod.iota g₁
    have hDq_mulA : ∀ g y, Dq (TowerMod.mulA g y) = TowerMod.mulA g (Dq y) := by
      intro g y
      simp only [Dq, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply,
        TowerMod.eps_mulA, TowerMod.iota_mulA, TowerMod.mulA_add_right]
      have ha : TowerMod.mulA Qold (TowerMod.mulA g (TowerMod.eps g₁ y)) =
          TowerMod.mulA g (TowerMod.mulA Qold (TowerMod.eps g₁ y)) := by
        rw [← TowerMod.mulA_mul, mul_comm Qold g, TowerMod.mulA_mul]
      have hb' : TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.mulA g (TowerMod.iota g₁ y)) =
          TowerMod.mulA g (TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ y)) := by
        rw [← TowerMod.mulA_mul, mul_comm (Qold ^ (p - 1)) g, TowerMod.mulA_mul]
      rw [ha, hb']
    have hDq_iota : ∀ y, Dq (TowerMod.iota e_ν y) = -TowerMod.iota e_ν (Dq y) := by
      intro y
      simp only [Dq, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply]
      have h1 : TowerMod.eps g₁ (TowerMod.iota e_ν y) = -TowerMod.iota e_ν (TowerMod.eps g₁ y) := by
        have hh := TowerMod.eps_iota_anticomm g₁ e_ν y
        rw [ite_eq_right hne.symm] at hh
        exact eq_neg_of_add_eq_zero_left hh
      have h2 := eq_neg_of_add_eq_zero_left (TowerMod.iota_anticomm g₁ e_ν y)
      rw [h1, h2, mulA_neg_right, mulA_neg_right, ← TowerMod.iota_mulA, ← TowerMod.iota_mulA,
        ← neg_add, ← map_add]
    have hEDq : E (Dq x) + Dq (E x) = TowerMod.mulA (Qold ^ (p - 1) + Qold * S_ν) x := by
      have hsum := TowerMod.eps_iota_anticomm g₁ g₁ x
      rw [ite_eq_left rfl] at hsum
      calc E (Dq x) + Dq (E x)
          = TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.eps g₁ (TowerMod.iota g₁ x)) +
            TowerMod.mulA S_ν (TowerMod.mulA Qold (TowerMod.iota g₁ (TowerMod.eps g₁ x))) +
            (TowerMod.mulA Qold (TowerMod.mulA S_ν (TowerMod.eps g₁ (TowerMod.iota g₁ x))) +
             TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ (TowerMod.eps g₁ x))) := by
              simp only [E, Dq, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply,
                map_add, TowerMod.eps_mulA, TowerMod.iota_mulA, TowerMod.eps_self, TowerMod.iota_self,
                TowerMod.mulA_zero_right]
              abel
        _ = TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.eps g₁ (TowerMod.iota g₁ x) + TowerMod.iota g₁ (TowerMod.eps g₁ x)) +
            TowerMod.mulA (Qold * S_ν) (TowerMod.eps g₁ (TowerMod.iota g₁ x) + TowerMod.iota g₁ (TowerMod.eps g₁ x)) := by
              rw [← TowerMod.mulA_mul, ← TowerMod.mulA_mul, mul_comm S_ν Qold, TowerMod.mulA_add_right,
                TowerMod.mulA_add_right]
              abel
        _ = TowerMod.mulA (Qold ^ (p - 1) + Qold * S_ν) x := by rw [hsum, TowerMod.mulA_add_left]
    have hcoeff : w * (Qold ^ (p - 1) + Qold * S_ν) = a e_ν * w * w * S_ν := eq_of_sub_eq_zero h_res_zero
    change Y (Dq x) - Dq (Y x) = _
    simp only [Y, LinearMap.comp_apply, TowerMod.mulALin_apply]
    rw [hDq_mulA, hDq_iota, mulA_neg_right, sub_neg_eq_add, ← TowerMod.mulA_add_right,
      ← map_add, hEDq, TowerMod.iota_mulA, ← TowerMod.mulA_mul, hcoeff]
  change (psiStepOp g₁ e_ν w S_ν) (genTowerDiff a b (psiStepOp g₁ e_ν (-w) S_ν x)) = _
  have hinv_eq : psiStepOp g₁ e_ν (-w) S_ν x = x - Y x := by
    simp only [psiStepOp_apply, mulA_neg_left, ← sub_eq_add_neg]; rfl
  have hfwd_eq : ∀ y, psiStepOp g₁ e_ν w S_ν y = y + Y y := fun _ => rfl
  rw [hinv_eq, hfwd_eq, map_sub, map_sub]
  have hD_decomp : ∀ y, genTowerDiff a b y =
      (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, TowerMod.mulA (a e) (TowerMod.eps e y)) +
      TowerMod.mulA (a e_ν) (TowerMod.eps e_ν y) +
      (TowerMod.mulA Qold (TowerMod.eps g₁ y) + TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ y)) := by
    intro y
    rw [genTowerDiff_apply]
    have h_eps_split : (∑ e : LayerIdx (k + 1) N, TowerMod.mulA (a e) (TowerMod.eps e y)) =
        (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, TowerMod.mulA (a e) (TowerMod.eps e y)) +
        TowerMod.mulA (a e_ν) (TowerMod.eps e_ν y) +
        TowerMod.mulA Qold (TowerMod.eps g₁ y) := by
      have hg1_in : g₁ ∈ Finset.univ.erase e_ν := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e_ν),
          ← Finset.add_sum_erase (Finset.univ.erase e_ν) _ hg1_in, ha_g1]
      ring
    have h_iota_split : (∑ i : Fin (N (Fin.last k)), TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ y)) =
        TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ y) := by
      rw [Finset.sum_eq_single ⟨0, hrk_pos⟩]
      · rw [hb_0]
      · intro i _ hi; rw [hb_ne i hi, TowerMod.mulA_zero_left]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [h_eps_split, h_iota_split]
    abel
  rw [hD_decomp x, hD_decomp (Y x)]
  simp only [map_add, map_sum]
  have hrest_cancel :
      (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, Y (TowerMod.mulA (a e) (TowerMod.eps e x))) -
      (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, TowerMod.mulA (a e) (TowerMod.eps e (Y x))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun e he => ?_
    have hg1 : e ≠ g₁ := (Finset.mem_erase.mp he).1
    have heν : e ≠ e_ν := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    rw [hY_mulA, hY_eps_ne e heν hg1 x, sub_self]
  have hrest_sq :
      (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, Y (TowerMod.mulA (a e) (TowerMod.eps e (Y x)))) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hg1 : e ≠ g₁ := (Finset.mem_erase.mp he).1
    have heν : e ≠ e_ν := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    rw [hY_mulA, hY_eps_sq_ne e heν hg1, TowerMod.mulA_zero_right]
  have heν_comm_full :
      Y (TowerMod.mulA (a e_ν) (TowerMod.eps e_ν x)) -
      TowerMod.mulA (a e_ν) (TowerMod.eps e_ν (Y x)) =
      -TowerMod.mulA (a e_ν * w) (TowerMod.eps g₁ x) -
      TowerMod.mulA (a e_ν * w * S_ν) (TowerMod.iota g₁ x) := by
    rw [hY_mulA, ← mulA_sub_right, hY_comm_eν, mulA_neg_right, ← TowerMod.mulA_mul]
    simp only [E, LinearMap.add_apply, LinearMap.comp_apply, TowerMod.mulALin_apply,
      TowerMod.mulA_add_right, ← TowerMod.mulA_mul]
    rw [show a e_ν * w * S_ν = a e_ν * (w * S_ν) from mul_assoc _ _ _]
    rw [mul_comm w S_ν, show a e_ν * (S_ν * w) = a e_ν * w * S_ν from by ring]
    abel
  have hDQ_sub :
      (TowerMod.mulA Qold (TowerMod.eps g₁ x) + TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ x)) -
      TowerMod.mulA (a e_ν * w) (TowerMod.eps g₁ x) -
      TowerMod.mulA (a e_ν * w * S_ν) (TowerMod.iota g₁ x) =
      TowerMod.mulA Qnew (TowerMod.eps g₁ x) + TowerMod.mulA (Qnew ^ (p - 1)) (TowerMod.iota g₁ x) := by
    have hD_Q_sub :
        TowerMod.mulA Qold (TowerMod.eps g₁ x) - TowerMod.mulA (a e_ν * w) (TowerMod.eps g₁ x) =
        TowerMod.mulA Qnew (TowerMod.eps g₁ x) := by
      have hQ : Qnew = Qold - a e_ν * w := eq_sub_of_add_eq (by rw [← hdiff]; ring)
      rw [hQ]
      simp_rw [sub_eq_add_neg, TowerMod.mulA_add_left, mulA_neg_left]
    have hD_Qp_sub :
        TowerMod.mulA (Qold ^ (p - 1)) (TowerMod.iota g₁ x) -
        TowerMod.mulA (a e_ν * w * S_ν) (TowerMod.iota g₁ x) =
        TowerMod.mulA (Qnew ^ (p - 1)) (TowerMod.iota g₁ x) := by
      have hQp : Qnew ^ (p - 1) = Qold ^ (p - 1) - a e_ν * w * S_ν :=
        eq_sub_of_add_eq (by rw [← hQ_sub_pow]; ring)
      rw [hQp]
      simp_rw [sub_eq_add_neg, TowerMod.mulA_add_left, mulA_neg_left]
    rw [← hD_Q_sub, ← hD_Qp_sub]; abel
  have hrhs_match : genTowerDiff (Function.update a g₁ Qnew)
      (Function.update b ⟨0, hrk_pos⟩ (Qnew ^ (p - 1))) x =
      (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, TowerMod.mulA (a e) (TowerMod.eps e x)) +
      TowerMod.mulA (a e_ν) (TowerMod.eps e_ν x) +
      TowerMod.mulA Qnew (TowerMod.eps g₁ x) +
      TowerMod.mulA (Qnew ^ (p - 1)) (TowerMod.iota g₁ x) := by
    rw [genTowerDiff_apply]
    have hg1_in : g₁ ∈ Finset.univ.erase e_ν := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have he1 : (∑ e : LayerIdx (k + 1) N, TowerMod.mulA (Function.update a g₁ Qnew e) (TowerMod.eps e x)) =
        (∑ e ∈ (Finset.univ.erase e_ν).erase g₁, TowerMod.mulA (a e) (TowerMod.eps e x)) +
        TowerMod.mulA (a e_ν) (TowerMod.eps e_ν x) +
        TowerMod.mulA Qnew (TowerMod.eps g₁ x) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e_ν),
          ← Finset.add_sum_erase (Finset.univ.erase e_ν) _ hg1_in,
          Function.update_of_ne hne, Function.update_self]
      have hcongr : ∑ e ∈ (Finset.univ.erase e_ν).erase g₁,
          TowerMod.mulA (Function.update a g₁ Qnew e) (TowerMod.eps e x) =
          ∑ e ∈ (Finset.univ.erase e_ν).erase g₁, TowerMod.mulA (a e) (TowerMod.eps e x) :=
        Finset.sum_congr rfl fun e he => by rw [Function.update_of_ne (Finset.mem_erase.mp he).1]
      rw [hcongr]; ring
    have hi1 : (∑ i : Fin (N (Fin.last k)),
        TowerMod.mulA (Function.update b ⟨0, hrk_pos⟩ (Qnew ^ (p - 1)) i) (TowerMod.iota ⟨Fin.last k, i⟩ x)) =
        TowerMod.mulA (Qnew ^ (p - 1)) (TowerMod.iota g₁ x) := by
      rw [Finset.sum_eq_single ⟨0, hrk_pos⟩]
      · rw [Function.update_self]
      · intro i _ hi
        rw [Function.update_of_ne hi, hb_ne i hi, TowerMod.mulA_zero_left]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [he1, hi1]
  rw [hrhs_match]
  exact psiStep_comb_helper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hrest_cancel heν_comm_full (by rw [← map_add]; exact hY_comm_DQ) hrest_sq hY_sq_eν
    (by rw [← map_add]; exact hY_D_Q_sq) hDQ_sub

lemma psiStepEquiv_conj_genTowerDiff {p m k : ℕ} [CharP L' p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hrk_pos : 0 < N (Fin.last k))
    {e_ν : LayerIdx (k + 1) N} (hne : e_ν ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    (w : SqZeroAlg L' m) (hw_pow : w ^ p = 0)
    (a : LayerIdx (k + 1) N → SqZeroAlg L' m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg L' m)
    (Qold Qnew : SqZeroAlg L' m)
    (ha_g1 : a ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ = Qold)
    (hb_0 : b ⟨0, hrk_pos⟩ = Qold ^ (p - 1))
    (hb_ne : ∀ i ≠ ⟨0, hrk_pos⟩, b i = 0)
    (hdiff : Qold - Qnew = a e_ν * w)
    (x : TowerMod L' m (k + 1) N) :
    let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
    let S_ν : SqZeroAlg L' m := ∑ b ∈ Finset.range (p - 1), Qold ^ b * Qnew ^ (p - 2 - b)
    psiStepEquiv hne w S_ν (genTowerDiff a b ((psiStepEquiv hne w S_ν).symm x)) =
      genTowerDiff (Function.update a g₁ Qnew) (Function.update b ⟨0, hrk_pos⟩ (Qnew ^ (p - 1))) x := by
  intro g₁ S_ν
  have hQ_sub_pow : Qold ^ (p - 1) - Qnew ^ (p - 1) = (a e_ν * w) * S_ν := by
    have h2 : 2 ≤ p := hp.two_le
    have h1 := geom_sum_sub_pow Qold Qnew (p - 2)
    rw [show p - 2 + 1 = p - 1 by omega] at h1
    rw [← hdiff]; exact h1.symm
  have h_res_zero : w * (Qold ^ (p - 1) + Qold * S_ν) - a e_ν * w * w * S_ν = 0 := by
    have _ : CharP (SqZeroAlg L' m) p := sqZeroAlg_charP
    have hfac : w * (Qold ^ (p - 1) + Qold * S_ν) - a e_ν * w * w * S_ν =
        w * (Qold ^ (p - 1) + Qnew * S_ν) := by
      have hQnew : Qnew = Qold - a e_ν * w := eq_sub_of_add_eq (by rw [← hdiff]; ring)
      rw [hQnew]; ring
    have hsum_full : Qold ^ (p - 1) + Qnew * S_ν =
        ∑ b ∈ Finset.range p, Qold ^ b * Qnew ^ (p - 1 - b) := by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_rhs => arg 1; rw [hp_eq]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      dsimp only [S_ν]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_lt : b < p - 1 := Finset.mem_range.mp hb
      have hexp : p - 1 - b = (p - 2 - b) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hfac, hsum_full, sum_pow_mul_pow_eq_sub_pow hp Qold Qnew, hdiff]
    calc w * (a e_ν * w) ^ (p - 1)
        = (a e_ν) ^ (p - 1) * (w ^ (p - 1) * w) := by rw [mul_pow]; ring
      _ = (a e_ν) ^ (p - 1) * w ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      _ = 0 := by rw [hw_pow, mul_zero]
  exact psiStepEquiv_conj_aux hrk_pos hne w S_ν a b Qold Qnew ha_g1 hb_0 hb_ne hdiff
    hQ_sub_pow h_res_zero x

lemma exists_psi_list_conj {p k m : ℕ} [CharP L' p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hrk_pos : 0 < N (Fin.last k))
    (a : LayerIdx (k + 1) N → SqZeroAlg L' m) (Q₀ : SqZeroAlg L' m)
    (hQ₀ : Q₀.IsHomog (p ^ k))
    (L : List (LayerIdx (k + 1) N × SqZeroAlg L' m))
    (hL : ∀ q ∈ L, q.1.1 < Fin.last k ∧ (a q.1).IsHomog (p ^ (q.1.1 : ℕ)) ∧
      q.2.IsHomog (p ^ k - p ^ (q.1.1 : ℕ))) :
    ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ b : Fin (N (Fin.last k)) → SqZeroAlg L' m,
        a ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ = Q₀ →
        b ⟨0, hrk_pos⟩ = Q₀ ^ (p - 1) →
        (∀ i ≠ ⟨0, hrk_pos⟩, b i = 0) →
        let Qend := Q₀ - (L.map fun q => a q.1 * q.2).sum
        ∀ x, Φ (genTowerDiff a b (Φ.symm x)) =
          genTowerDiff
            (Function.update a ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ Qend)
            (Function.update b ⟨0, hrk_pos⟩ (Qend ^ (p - 1))) x) := by
  let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
  have hS_hom : ∀ Q₁ Q₂ : SqZeroAlg L' m, Q₁.IsHomog (p ^ k) → Q₂.IsHomog (p ^ k) →
      (∑ b ∈ Finset.range (p - 1), Q₁ ^ b * Q₂ ^ (p - 2 - b)).IsHomog ((p - 2) * p ^ k) := by
    intro Q₁ Q₂ h1 h2
    refine sqZeroAlg_isHomog_sum (Finset.range (p - 1)) _ _ fun b hb => ?_
    have hb_lt : b < p - 1 := Finset.mem_range.mp hb
    have hdeg : b * p ^ k + (p - 2 - b) * p ^ k = (p - 2) * p ^ k := by
      rw [← add_mul, show b + (p - 2 - b) = p - 2 by omega]
    simpa only [hdeg] using (h1.pow b).mul (h2.pow (p - 2 - b))
  have hQ_sub_hom : ∀ (Q₁ : SqZeroAlg L' m) (q : LayerIdx (k + 1) N × SqZeroAlg L' m),
      Q₁.IsHomog (p ^ k) → q.1.1 < Fin.last k → (a q.1).IsHomog (p ^ (q.1.1 : ℕ)) →
      q.2.IsHomog (p ^ k - p ^ (q.1.1 : ℕ)) → (Q₁ - a q.1 * q.2).IsHomog (p ^ k) := by
    intro Q₁ q h1 hlt haq hwq
    refine sqZeroAlg_isHomog_sub h1 ?_
    have hle_k : (q.1.1 : ℕ) ≤ k := le_of_lt hlt
    have hpow_le : p ^ (q.1.1 : ℕ) ≤ p ^ k := Nat.pow_le_pow_right hp.pos hle_k
    have hdeg : p ^ (q.1.1 : ℕ) + (p ^ k - p ^ (q.1.1 : ℕ)) = p ^ k := Nat.add_sub_of_le hpow_le
    simpa only [hdeg] using haq.mul hwq
  have hQ_list : ∀ L_arg : List (LayerIdx (k + 1) N × SqZeroAlg L' m),
      (∀ q ∈ L_arg, q.1.1 < Fin.last k ∧ (a q.1).IsHomog (p ^ (q.1.1 : ℕ)) ∧
        q.2.IsHomog (p ^ k - p ^ (q.1.1 : ℕ))) →
      (Q₀ - (L_arg.map fun q => a q.1 * q.2).sum).IsHomog (p ^ k) := by
    intro L_arg hL_arg
    induction L_arg with
    | nil => simpa using hQ₀
    | cons q' tl' ih' =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_comm, sub_add_eq_sub_sub]
      obtain ⟨hlt', ha', hw'⟩ := hL_arg q' (List.mem_cons_self ..)
      exact hQ_sub_hom _ q' (ih' (fun q hq => hL_arg q (List.mem_cons_of_mem q' hq))) hlt' ha' hw'
  induction L with
  | nil =>
    refine ⟨LinearEquiv.refl L' _, fun _ _ h => h, fun _ _ h => h,
      fun b hag hb0 _ x => ?_⟩
    simp only [List.map_nil, List.sum_nil, sub_zero]
    refine genTowerDiff_congr ?_ ?_ x
    · funext e
      by_cases he : e = g₁
      · subst he; rw [Function.update_self, hag]
      · rw [Function.update_of_ne he]
    · funext i
      by_cases hi : i = ⟨0, hrk_pos⟩
      · subst hi; rw [Function.update_self, hb0]
      · rw [Function.update_of_ne hi]
  | cons hd tl ih =>
    obtain ⟨ihΦ, ih_wt, ih_inv, ih_conj⟩ :=
      ih (fun q hq => hL q (List.mem_cons_of_mem hd hq))
    obtain ⟨h_lt, ha_hom, hw_hom⟩ := hL hd (List.mem_cons_self ..)
    have hne : hd.1 ≠ g₁ := fun h => ne_of_lt h_lt (congrArg Sigma.fst h)
    have hle : hd.1.1 ≤ Fin.last k := le_of_lt h_lt
    have hpow_pos : 0 < p ^ k - p ^ (hd.1.1 : ℕ) := by
      have hlt_pow : p ^ (hd.1.1 : ℕ) < p ^ k := Nat.pow_lt_pow_right hp.one_lt h_lt
      omega
    have hw_pow : hd.2 ^ p = 0 := pow_char_eq_zero_of_isHomog_pos hp hpow_pos hw_hom
    let Qmid : SqZeroAlg L' m := Q₀ - (tl.map fun q => a q.1 * q.2).sum
    let Qend : SqZeroAlg L' m := Q₀ - ((hd :: tl).map fun q => a q.1 * q.2).sum
    have hQmid : Qmid.IsHomog (p ^ k) := hQ_list tl (fun q hq => hL q (List.mem_cons_of_mem hd hq))
    have hQend : Qend.IsHomog (p ^ k) := hQ_list (hd :: tl) hL
    let S_ν : SqZeroAlg L' m := ∑ b ∈ Finset.range (p - 1), Qmid ^ b * Qend ^ (p - 2 - b)
    have hSν : S_ν.IsHomog ((p - 2) * p ^ k) := hS_hom Qmid Qend hQmid hQend
    let Φ₁ := psiStepEquiv (m := m) (k := k) (N := N) hne hd.2 S_ν
    refine ⟨ihΦ.trans Φ₁,
      fun h x hx => psiStepEquiv_isTWeight hp.two_le hrk_pos hle hne hw_hom hSν (ih_wt h x hx),
      fun h y hy => by
        refine ih_inv h _ ?_
        have hneg : (-hd.2).IsHomog (p ^ k - p ^ (hd.1.1 : ℕ)) := sqZeroAlg_isHomog_neg hw_hom
        exact psiStepEquiv_isTWeight hp.two_le hrk_pos hle hne hneg hSν hy,
      fun b hag hb0 hbne x => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, ih_conj b hag hb0 hbne (Φ₁.symm x)]
    have hdiff_step : Qmid - Qend = Function.update a g₁ Qmid hd.1 * hd.2 := by
      rw [Function.update_of_ne hne]
      dsimp only [Qmid, Qend]
      simp only [List.map_cons, List.sum_cons]
      ring
    have hstep := psiStepEquiv_conj_genTowerDiff hp hrk_pos hne hd.2 hw_pow
      (Function.update a g₁ Qmid) (Function.update b ⟨0, hrk_pos⟩ (Qmid ^ (p - 1)))
      Qmid Qend (Function.update_self g₁ Qmid a) (Function.update_self _ _ b)
      (fun i hi => by rw [Function.update_of_ne hi, hbne i hi]) hdiff_step x
    dsimp only [S_ν, Qend] at hstep ⊢
    change Φ₁ (genTowerDiff (Function.update a g₁ Qmid)
      (Function.update b ⟨0, hrk_pos⟩ (Qmid ^ (p - 1))) (Φ₁.symm x)) = _
    rw [hstep]
    refine genTowerDiff_congr ?_ ?_ x
    · funext e
      by_cases he : e = g₁
      · subst he
        change Function.update (Function.update a g₁ Qmid) g₁ _ g₁ =
          Function.update a g₁ _ g₁
        rw [Function.update_self, Function.update_self]
      · have he' : e ≠ ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ := he
        rw [Function.update_of_ne he', Function.update_of_ne he, Function.update_of_ne he']
    · funext i; by_cases hi : i = ⟨0, hrk_pos⟩ <;> simp [hi, List.map_cons, List.sum_cons]

end PsiStep

/-! ### Top-layer Koszul syzygy construction (`TopPoly`) -/

section TopPoly

private lemma isHomog_aeval_of_isHomogeneous {n d D m : ℕ}
    (v : Fin n → SqZeroAlg L' m) (hv : ∀ i : Fin n, (v i).IsHomog D)
    (F : MvPolynomial (Fin n) L') (hF : F.IsHomogeneous d) :
    (MvPolynomial.aeval v F).IsHomog (d * D) := by
  rw [F.as_sum, map_sum]
  refine sqZeroAlg_isHomog_sum F.support _ _ fun s hs => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def]
  refine SqZeroAlg.IsHomog.smul _ ?_
  rw [Finsupp.prod, map_prod]
  simp_rw [map_pow, MvPolynomial.aeval_X]
  have hsum : ∑ i ∈ s.support, s i = d := by
    have hm : s.degree = d := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hs) (hF.coeff_eq_zero hne)
    change (∑ i ∈ s.support, s i) = d at hm
    exact hm
  have hprod := SqZeroAlg.IsHomog.prod s.support (fun i => s i * D) (fun i => v i ^ s i)
    fun i _ => (hv i).pow (s i)
  have hdeg : ∑ i ∈ s.support, s i * D = d * D := by
    rw [← Finset.sum_mul, hsum]
  rwa [hdeg] at hprod

/-- Top-layer Koszul polynomial `B_i(X)` from Step 1 of Lemma `lem:conj`. -/
def topB_poly {n : ℕ} (p : ℕ) (M_k M_inv_k : Matrix (Fin n) (Fin n) L') (hrk_pos : 0 < n)
    (i : Fin n) : MvPolynomial (Fin n) L' :=
  ∑ j : Fin n,
    MvPolynomial.C (M_inv_k j i * (M_k ⟨0, hrk_pos⟩ j) ^ p) *
      (∑ m : Fin n, MvPolynomial.C (M_inv_k j m) * MvPolynomial.X m) ^ (p - 1)

lemma topB_poly_isHomogeneous {n : ℕ} (p : ℕ) (M_k M_inv_k : Matrix (Fin n) (Fin n) L')
    (hrk_pos : 0 < n) (i : Fin n) :
    (topB_poly p M_k M_inv_k hrk_pos i).IsHomogeneous (p - 1) := by
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ => ?_
  have hc : (MvPolynomial.C (M_inv_k j i * (M_k ⟨0, hrk_pos⟩ j) ^ p) : MvPolynomial (Fin n) L').IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hlin : (∑ m : Fin n, MvPolynomial.C (M_inv_k j m) * MvPolynomial.X m :
      MvPolynomial (Fin n) L').IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun m _ => ?_
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ m)
  have hpow : ((∑ m : Fin n, MvPolynomial.C (M_inv_k j m) * MvPolynomial.X m :
      MvPolynomial (Fin n) L') ^ (p - 1)).IsHomogeneous (p - 1) := by
    simpa using hlin.pow (p - 1)
  simpa only [zero_add] using hc.mul hpow

lemma topB_poly_syzygy {n p : ℕ} [CharP L' p] (hp : p.Prime)
    (M_k M_inv_k : Matrix (Fin n) (Fin n) L') (hMI : M_k * M_inv_k = 1) (hrk_pos : 0 < n) :
    ∑ i : Fin n, MvPolynomial.X i * topB_poly p M_k M_inv_k hrk_pos i =
      MvPolynomial.X ⟨0, hrk_pos⟩ ^ p := by
  let Y : Fin n → MvPolynomial (Fin n) L' := fun j =>
    ∑ m : Fin n, MvPolynomial.C (M_inv_k j m) * MvPolynomial.X m
  have hLHS : ∑ i : Fin n, MvPolynomial.X i * topB_poly p M_k M_inv_k hrk_pos i =
      ∑ j : Fin n, MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) * Y j ^ p := by
    calc ∑ i : Fin n, MvPolynomial.X i * topB_poly p M_k M_inv_k hrk_pos i
        = ∑ i : Fin n, ∑ j : Fin n,
            MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) * (Y j) ^ (p - 1) *
              (MvPolynomial.C (M_inv_k j i) * MvPolynomial.X i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [topB_poly, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]
            ring
      _ = ∑ j : Fin n, MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) * (Y j) ^ (p - 1) *
            ∑ i : Fin n, MvPolynomial.C (M_inv_k j i) * MvPolynomial.X i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      _ = ∑ j : Fin n, MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) * Y j ^ p := by
            refine Finset.sum_congr rfl fun j _ => ?_
            change MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) * (Y j) ^ (p - 1) * Y j = _
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le]
  have hYp : ∀ j : Fin n, Y j ^ p =
      ∑ m : Fin n, MvPolynomial.C ((M_inv_k j m) ^ p) * MvPolynomial.X m ^ p := by
    intro j
    dsimp only [Y]
    conv_lhs => rw [← pow_one p]
    rw [frob_pow_sum hp 1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_one, mul_pow, ← map_pow]
  simp_rw [hLHS, hYp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcollapse : ∀ m : Fin n,
      (∑ j : Fin n, MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) *
        (MvPolynomial.C ((M_inv_k j m) ^ p) * MvPolynomial.X m ^ p)) =
      if m = ⟨0, hrk_pos⟩ then MvPolynomial.X m ^ p else 0 := by
    intro m
    have hpull : (∑ j : Fin n, MvPolynomial.C ((M_k ⟨0, hrk_pos⟩ j) ^ p) *
        (MvPolynomial.C ((M_inv_k j m) ^ p) * MvPolynomial.X m ^ p)) =
        MvPolynomial.C (∑ j : Fin n, (M_k ⟨0, hrk_pos⟩ j * M_inv_k j m) ^ p) * MvPolynomial.X m ^ p := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, map_mul]
      ring
    have hpow1 :
        (MvPolynomial.C (∑ j : Fin n, (M_k ⟨0, hrk_pos⟩ j * M_inv_k j m) ^ p) :
          MvPolynomial (Fin n) L') =
        MvPolynomial.C (∑ j : Fin n, (M_k ⟨0, hrk_pos⟩ j * M_inv_k j m) ^ (p ^ 1)) := by
      simp only [pow_one]
    rw [hpull, hpow1, ← frob_pow_sum hp 1 Finset.univ (fun j => M_k ⟨0, hrk_pos⟩ j * M_inv_k j m),
      pow_one]
    have hdot : ∑ j : Fin n, M_k ⟨0, hrk_pos⟩ j * M_inv_k j m =
        (M_k * M_inv_k) ⟨0, hrk_pos⟩ m := rfl
    rw [hdot, hMI, Matrix.one_apply]
    by_cases hm : m = ⟨0, hrk_pos⟩
    · subst hm; simp
    · have hm' : (⟨0, hrk_pos⟩ : Fin n) ≠ m := Ne.symm hm
      rw [ite_eq_right hm, ite_eq_right hm', zero_pow hp.ne_zero, map_zero, zero_mul]
  simp_rw [hcollapse, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end TopPoly

/-! ### Universal multi-step fiber conjugation (Lemma `lem:conj`) -/

section UniversalConj

private lemma block_frob_matrix_inv {p k : ℕ} [CharP L' p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (P Q : Matrix (Fin (N 0)) (Fin (N 0)) L')
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP_block : ∀ (r : Fin (k + 1)) (j : Fin (N r)) (i : Fin (N 0)),
      N r ≤ (i : ℕ) → P ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ i = 0)
    (hQ_block : ∀ (r : Fin (k + 1)) (i : Fin (N r)) (j : Fin (N 0)),
      N r ≤ (j : ℕ) → Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ j = 0)
    (r : Fin (k + 1)) :
    let M : Matrix (Fin (N r)) (Fin (N r)) L' := Matrix.of fun i j =>
      (P ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
         ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) ^ (p ^ (r : ℕ))
    let Minv : Matrix (Fin (N r)) (Fin (N r)) L' := Matrix.of fun i j =>
      (Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
         ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) ^ (p ^ (r : ℕ))
    M * Minv = 1 ∧ Minv * M = 1 ∧ M.det ≠ 0 ∧ M⁻¹ = Minv := by
  intro M Minv
  let P_r : Matrix (Fin (N r)) (Fin (N r)) L' := Matrix.of fun i j =>
    P ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
      ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩
  let Q_r : Matrix (Fin (N r)) (Fin (N r)) L' := Matrix.of fun i j =>
    Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
      ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩
  have hPrQr : P_r * Q_r = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hfull : (∑ t : Fin (N 0),
        P ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ t *
        Q t ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩) =
        if i = l then 1 else 0 := by
      have hh := congrFun (congrFun hPQ ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩)
        ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hh
      rw [hh]
      by_cases hi : i = l
      · subst hi; simp
      · have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ : Fin (N 0)) ≠
            ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩ :=
          fun h => hi (Fin.ext (Fin.mk.inj h))
        rw [ite_eq_right hi, ite_eq_right hne]
    rw [← hfull, sum_fin_split (hN (Fin.zero_le r)) (fun t =>
        P ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ t *
        Q t ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩)]
    have hhi : ∑ t : Fin (N 0 - N r),
        P ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ ⟨N r + t.1, by omega⟩ *
        Q ⟨N r + t.1, by omega⟩ ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩ = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [hP_block r i ⟨N r + t.1, by omega⟩ (by simp), zero_mul]
    rw [hhi, add_zero]
    rfl
  have hQrPr : Q_r * P_r = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hfull : (∑ t : Fin (N 0),
        Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ t *
        P t ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩) =
        if i = l then 1 else 0 := by
      have hh := congrFun (congrFun hQP ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩)
        ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hh
      rw [hh]
      by_cases hi : i = l
      · subst hi; simp
      · have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ : Fin (N 0)) ≠
            ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩ :=
          fun h => hi (Fin.ext (Fin.mk.inj h))
        rw [ite_eq_right hi, ite_eq_right hne]
    rw [← hfull, sum_fin_split (hN (Fin.zero_le r)) (fun t =>
        Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ t *
        P t ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩)]
    have hhi : ∑ t : Fin (N 0 - N r),
        Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ ⟨N r + t.1, by omega⟩ *
        P ⟨N r + t.1, by omega⟩ ⟨l.1, Nat.lt_of_lt_of_le l.2 (hN (Fin.zero_le r))⟩ = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [hQ_block r i ⟨N r + t.1, by omega⟩ (by simp), zero_mul]
    rw [hhi, add_zero]
    rfl
  have hMM : M * Minv = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Minv, Matrix.of_apply, ← mul_pow, ← frob_pow_sum hp (r : ℕ)]
    have h1 := congrFun (congrFun hPrQr i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    change (∑ j : Fin (N r), P_r i j * Q_r j l) ^ (p ^ (r : ℕ)) = if i = l then 1 else 0
    rw [h1]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hMM2 : Minv * M = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Minv, Matrix.of_apply, ← mul_pow, ← frob_pow_sum hp (r : ℕ)]
    have h1 := congrFun (congrFun hQrPr i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    change (∑ j : Fin (N r), Q_r i j * P_r j l) ^ (p ^ (r : ℕ)) = if i = l then 1 else 0
    rw [h1]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M * Minv).det = (1 : Matrix (Fin (N r)) (Fin (N r)) L').det := congrArg Matrix.det hMM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨hMM, hMM2, hdet, Matrix.inv_eq_right_inv hMM⟩

private lemma top_layer_koszul_data {n p : ℕ} (hp : p.Prime)
    (i₀ : Fin n) (Bpoly : Fin n → MvPolynomial (Fin n) L')
    (hB_hom : ∀ i : Fin n, (Bpoly i).IsHomogeneous (p - 1))
    (hXB : ∑ i : Fin n, MvPolynomial.X i * Bpoly i = MvPolynomial.X i₀ ^ p) :
    let Cpoly : Fin n → MvPolynomial (Fin n) L' := fun i =>
      Bpoly i - if i = i₀ then MvPolynomial.X i₀ ^ (p - 1) else 0
    ∃ Fpoly : Fin n → Fin n → MvPolynomial (Fin n) L',
      (∀ i j, (Fpoly i j).IsHomogeneous (p - 2)) ∧
      ∀ k : Fin n, Cpoly k = ∑ i : Fin n, ∑ j : Fin n,
        Fpoly i j * ((if k = i then MvPolynomial.X j else 0) -
                     (if k = j then MvPolynomial.X i else 0)) := by
  intro Cpoly
  have hC_hom : ∀ i : Fin n, (Cpoly i).IsHomogeneous ((p - 2) + 1) := by
    intro i
    rw [show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
    refine (hB_hom i).sub ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X_pow i₀ (p - 1)
    · exact MvPolynomial.isHomogeneous_zero _ _ (p - 1)
  have hC_syz : ∑ i : Fin n, MvPolynomial.X i * Cpoly i = 0 := by
    simp only [Cpoly, mul_sub, Finset.sum_sub_distrib, hXB]
    have h2 : ∑ i : Fin n, MvPolynomial.X i *
        (if i = i₀ then (MvPolynomial.X i₀) ^ (p - 1) else (0 : MvPolynomial (Fin n) L')) =
        MvPolynomial.X i₀ ^ p := by
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left rfl, ← pow_succ', Nat.sub_add_cancel hp.one_le]
      · intro i _ hi; rw [ite_eq_right hi, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    rw [h2, sub_self]
  exact AdditiveBases.poly_koszul_syzygy n (p - 2) Cpoly hC_hom hC_syz

/-- **Lemma `lem:conj`** on an explicit adapted nested basis `(v', P, Q)`:
    Conjugates the fiber complex at `τ i = (β i) ^ (p ^ (k + 1))` cleanly to
    `towerDiff p k hN v' (fun i => if i = ⟨0, hrk_pos⟩ then 1 else 0)`. -/
theorem universal_fiber_conjugation_of_adapted {p k m : ℕ} [CharP L' p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (β : Fin (N (Fin.last k)) → L')
    (hrk_pos : 0 < N (Fin.last k))
    (v' : Fin (N 0) → Fin m → L')
    (P Q : Matrix (Fin (N 0)) (Fin (N 0)) L')
    (hv'_eq_Pu : ∀ i : Fin (N 0), v' i = ∑ j : Fin (N 0), P i j • u j)
    (_hu_eq_Qv' : ∀ i : Fin (N 0), u i = ∑ j : Fin (N 0), Q i j • v' j)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP_block : ∀ (r : Fin (k + 1)) (j : Fin (N r)) (i : Fin (N 0)),
      N r ≤ (i : ℕ) → P ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ i = 0)
    (hQ_block : ∀ (r : Fin (k + 1)) (i : Fin (N r)) (j : Fin (N 0)),
      N r ≤ (j : ℕ) → Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩ j = 0)
    (hP0_eq_β : ∀ j : Fin (N 0),
      P ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ j =
        if hj : (j : ℕ) < N (Fin.last k) then β ⟨j, hj⟩ else 0) :
    ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ x : TowerMod L' m (k + 1) N,
        Φ (towerDiff p k hN u (fun i => (β i) ^ (p ^ (k + 1))) (Φ.symm x)) =
          towerDiff p k hN v' (fun i => if i = ⟨0, hrk_pos⟩ then 1 else 0) x) := by
  let M : ∀ r : Fin (k + 1), Matrix (Fin (N r)) (Fin (N r)) L' := fun r =>
    Matrix.of fun i j =>
      (P ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
         ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) ^ (p ^ (r : ℕ))
  let Minv : ∀ r : Fin (k + 1), Matrix (Fin (N r)) (Fin (N r)) L' := fun r =>
    Matrix.of fun i j =>
      (Q ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))⟩
         ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) ^ (p ^ (r : ℕ))
  have hM_props := fun r => block_frob_matrix_inv (p := p) hp hN P Q hPQ hQP hP_block hQ_block r
  have hM_det : ∀ r, (M r).det ≠ 0 := fun r => (hM_props r).2.2.1
  -- Step 0: Multi-layer matrix conjugation
  obtain ⟨Φ₀, h0_wt, h0_inv, h0_conj⟩ :=
    exists_all_layers_basis_change_conj (p := p) (m := m) M hM_det
  let a₀ : LayerIdx (k + 1) N → SqZeroAlg L' m := fun e =>
    ∑ j : Fin (N e.1), M e.1 e.2 j • divPow (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))
  let b₀ : Fin (N (Fin.last k)) → SqZeroAlg L' m := fun i =>
    ∑ j : Fin (N (Fin.last k)), (M (Fin.last k))⁻¹ j i •
      (((β j) ^ (p ^ (k + 1))) •
        (divPow (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1))
  have hΦ₀_spec : ∀ x, Φ₀ (towerDiff p k hN u (fun i => (β i) ^ (p ^ (k + 1))) (Φ₀.symm x)) =
      genTowerDiff a₀ b₀ x := fun x => by
    change Φ₀ (genTowerDiff _ _ (Φ₀.symm x)) = _
    rw [h0_conj]
  -- Step 1: Koszul elimination on top layer
  let n : ℕ := N (Fin.last k)
  let Mk := M (Fin.last k)
  let Minvk := Minv (Fin.last k)
  have hMkMinvk : Mk * Minvk = 1 := (hM_props (Fin.last k)).1
  have hMinvkMk : Minvk * Mk = 1 := (hM_props (Fin.last k)).2.1
  have hMk_inv : Mk⁻¹ = Minvk := (hM_props (Fin.last k)).2.2.2
  let i₀Top : Fin n := ⟨0, hrk_pos⟩
  let Bpoly : Fin n → MvPolynomial (Fin n) L' := topB_poly p Mk Minvk hrk_pos
  let Cpoly : Fin n → MvPolynomial (Fin n) L' := fun i =>
    Bpoly i - if i = i₀Top then MvPolynomial.X i₀Top ^ (p - 1) else 0
  obtain ⟨Fpoly, hF_hom, hC_eq⟩ := top_layer_koszul_data hp i₀Top Bpoly
    (topB_poly_isHomogeneous p Mk Minvk hrk_pos)
    (topB_poly_syzygy hp Mk Minvk hMkMinvk hrk_pos)
  let aTop : Fin n → SqZeroAlg L' m := fun m' => a₀ ⟨Fin.last k, m'⟩
  have haTop_hom : ∀ m' : Fin n, (aTop m').IsHomog (p ^ k) := by
    intro m'
    refine sqZeroAlg_isHomog_sum Finset.univ _ _ fun j _ => ?_
    refine SqZeroAlg.IsHomog.smul _ ?_
    simpa [Fin.val_last] using divPow_isHomog
      (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ (Fin.last k : ℕ))
  let Hmat : Fin n → Fin n → SqZeroAlg L' m := fun i j => MvPolynomial.aeval aTop (Fpoly i j)
  have hH_hom : ∀ i j : Fin n, (Hmat i j).IsHomog ((p - 2) * p ^ k) :=
    fun i j => isHomog_aeval_of_isHomogeneous aTop haTop_hom (Fpoly i j) (hF_hom i j)
  have haeval_B : ∀ i : Fin n, MvPolynomial.aeval aTop (Bpoly i) = b₀ i := by
    intro i
    dsimp only [Bpoly, topB_poly]
    rw [map_sum]
    dsimp only [b₀]
    rw [hMk_inv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, MvPolynomial.aeval_C, map_sum]
    have hM0_eq_β : Mk ⟨0, hrk_pos⟩ j = (β j) ^ (p ^ k) := by
      dsimp only [Mk, M]
      rw [Matrix.of_apply, Fin.val_last,
        hP0_eq_β ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩]
      split_ifs with hj
      · rfl
      · exact absurd j.2 hj
    have hu_eq_aTop :
        ∑ m' : Fin n, MvPolynomial.aeval aTop (MvPolynomial.C (Minvk j m') * MvPolynomial.X m') =
        divPow (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k) := by
      simp_rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ← Algebra.smul_def]
      calc ∑ m' : Fin n, Minvk j m' • aTop m'
          = ∑ m' : Fin n, ∑ j' : Fin n, (Minvk j m' * Mk m' j') •
              divPow (u ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k) := by
              refine Finset.sum_congr rfl fun m' _ => ?_
              simp only [aTop, a₀, Fin.val_last, Finset.smul_sum, smul_smul]
              rfl
        _ = ∑ j' : Fin n, ((Minvk * Mk) j j') •
              divPow (u ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => by rw [← Finset.sum_smul]; rfl
        _ = _ := by
              rw [hMinvkMk, Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'; simp [Ne.symm hj']
              · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hu_eq_aTop, hM0_eq_β]
    change algebraMap L' (SqZeroAlg L' m) (Minvk j i * ((β j) ^ (p ^ k)) ^ p) *
        (divPow (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1) =
      Minvk j i • (((β j) ^ (p ^ (k + 1))) •
        (divPow (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1))
    rw [← pow_mul, ← pow_succ, smul_smul, ← Algebra.smul_def]
  let allOffDiag : List (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2)).toList
  let L₁ : List (Fin n × Fin n × SqZeroAlg L' m) :=
    allOffDiag.map fun q => (q.1, q.2, Hmat q.1 q.2)
  have hL₁ : ∀ q ∈ L₁, q.1 ≠ q.2.1 ∧ q.2.2.IsHomog ((p - 2) * p ^ k) := by
    intro q hq
    rw [List.mem_map] at hq
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hq
    have hij_ne : i ≠ j := (Finset.mem_filter.mp (Finset.mem_toList.mp hij)).2
    exact ⟨hij_ne, hH_hom i j⟩
  obtain ⟨Φ₁, h1_wt, h1_inv, h1_conj⟩ :=
    exists_towerIotaIota_list_conj (p := p) (N := N) hp.two_le L₁ hL₁
  let b₁ : Fin n → SqZeroAlg L' m := fun i =>
    if i = ⟨0, hrk_pos⟩ then aTop ⟨0, hrk_pos⟩ ^ (p - 1) else 0
  have hb₁_eq : ∀ l : Fin n,
      b₀ l + (L₁.map fun q =>
        (if l = q.2.1 then q.2.2 * a₀ ⟨Fin.last k, q.1⟩ else 0) -
        (if l = q.1 then q.2.2 * a₀ ⟨Fin.last k, q.2.1⟩ else 0)).sum = b₁ l := by
    intro l
    have hnd : allOffDiag.Nodup := Finset.nodup_toList _
    have hsum_L1 : (L₁.map fun q =>
        (if l = q.2.1 then q.2.2 * a₀ ⟨Fin.last k, q.1⟩ else 0) -
        (if l = q.1 then q.2.2 * a₀ ⟨Fin.last k, q.2.1⟩ else 0)).sum =
        -MvPolynomial.aeval aTop (Cpoly l) := by
      dsimp only [L₁]
      rw [List.map_map]
      change (allOffDiag.map fun q : Fin n × Fin n =>
        (if l = q.2 then Hmat q.1 q.2 * aTop q.1 else 0) -
        (if l = q.1 then Hmat q.1 q.2 * aTop q.2 else 0)).sum = _
      rw [← List.sum_toFinset _ hnd]
      have hfin : allOffDiag.toFinset =
          (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2) := by
        ext q; simp [allOffDiag]
      rw [hfin]
      have hadd_diag :
          ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2),
            ((if l = q.2 then Hmat q.1 q.2 * aTop q.1 else 0) -
             (if l = q.1 then Hmat q.1 q.2 * aTop q.2 else 0)) =
          ∑ q : Fin n × Fin n,
            ((if l = q.2 then Hmat q.1 q.2 * aTop q.1 else 0) -
             (if l = q.1 then Hmat q.1 q.2 * aTop q.2 else 0)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin n × Fin n => q.1 ≠ q.2)]
        have hdiag0 : ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => ¬ q.1 ≠ q.2),
            ((if l = q.2 then Hmat q.1 q.2 * aTop q.1 else 0) -
             (if l = q.1 then Hmat q.1 q.2 * aTop q.2 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqeq : q.1 = q.2 := by
            have := (Finset.mem_filter.mp hq).2
            push Not at this
            exact this
          rw [hqeq, sub_self]
        rw [hdiag0, add_zero]
      have hCl := hC_eq l
      dsimp only at hCl
      dsimp only [Cpoly]
      rw [hadd_diag, Fintype.sum_prod_type, hCl, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_sub]
      have hxi : MvPolynomial.aeval aTop
          (if l = i then MvPolynomial.X j else (0 : MvPolynomial (Fin n) L')) =
          if l = i then aTop j else 0 := by split_ifs <;> simp
      have hxj : MvPolynomial.aeval aTop
          (if l = j then MvPolynomial.X i else (0 : MvPolynomial (Fin n) L')) =
          if l = j then aTop i else 0 := by split_ifs <;> simp
      change (if l = j then Hmat i j * aTop i else 0) -
          (if l = i then Hmat i j * aTop j else 0) =
        -(Hmat i j * (MvPolynomial.aeval aTop
            (if l = i then MvPolynomial.X j else (0 : MvPolynomial (Fin n) L')) -
                      MvPolynomial.aeval aTop
            (if l = j then MvPolynomial.X i else (0 : MvPolynomial (Fin n) L'))))
      rw [hxi, hxj]
      split_ifs <;> ring
    rw [← haeval_B l, hsum_L1]
    dsimp only [Cpoly, b₁]
    rw [map_sub]
    split_ifs with hl
    · subst hl
      rw [map_pow, MvPolynomial.aeval_X]
      ring
    · rw [map_zero]
      ring
  -- Divided-power target differences relative to `a₀`
  let a_tgt : LayerIdx (k + 1) N → SqZeroAlg L' m := fun e =>
    divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))
  have hL_ri : ∀ (r : Fin (k + 1)) (i : Fin (N r)),
      ∃ L : List (LayerIdx (k + 1) N × SqZeroAlg L' m),
        (∀ q ∈ L, q.1.1 < r ∧ q.2.IsHomog (p ^ (r : ℕ) - p ^ (q.1.1 : ℕ))) ∧
        a_tgt ⟨r, i⟩ = a₀ ⟨r, i⟩ - (L.map fun q => q.2 * a₀ q.1).sum := by
    intro r i
    have hi0 : i.1 < N 0 := Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le r))
    have hv_split : v' ⟨i.1, hi0⟩ =
        ∑ j : Fin (N r),
          P ⟨i.1, hi0⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ •
            u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ := by
      rw [hv'_eq_Pu ⟨i.1, hi0⟩, sum_fin_split (hN (Fin.zero_le r)) (fun j => P ⟨i.1, hi0⟩ j • u j)]
      have htail0 : ∑ l : Fin (N 0 - N r),
          P ⟨i.1, hi0⟩ ⟨N r + l.1, by omega⟩ • u ⟨N r + l.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [hP_block r i ⟨N r + l.1, by omega⟩ (by simp), zero_smul]
      rw [htail0, add_zero]
    obtain ⟨w, hw_hom, hw_eq⟩ := divPow_linearComb_sub_mem hp
      (fun j : Fin (N r) => u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩)
      (fun j : Fin (N r) => P ⟨i.1, hi0⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩)
      (r : ℕ)
    rw [← hv_split] at hw_eq
    have ha0_match :
        ∑ j : Fin (N r),
          (P ⟨i.1, hi0⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ ^ (p ^ (r : ℕ))) •
            divPow (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩) (p ^ (r : ℕ)) =
        a₀ ⟨r, i⟩ := rfl
    rw [ha0_match] at hw_eq
    let fTerm : Fin (N r) → Fin (r : ℕ) → List (LayerIdx (k + 1) N × SqZeroAlg L' m) :=
      fun ℓ s =>
        let sIdx : Fin (k + 1) := ⟨s.1, by omega⟩
        have hs_le : sIdx ≤ r := le_of_lt (by change s.1 < (r : ℕ); exact s.2)
        let ℓ_s : Fin (N sIdx) := ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN hs_le)⟩
        (List.finRange (N sIdx)).map fun m' =>
          (⟨sIdx, m'⟩, -(Minv sIdx ℓ_s m' • w ℓ s))
    let L_ri : List (LayerIdx (k + 1) N × SqZeroAlg L' m) :=
      (List.finRange (N r)).flatMap fun ℓ => (List.finRange (r : ℕ)).flatMap (fTerm ℓ)
    refine ⟨L_ri, ?_, ?_⟩
    · intro q hq
      dsimp only [L_ri] at hq
      rw [List.mem_flatMap] at hq
      obtain ⟨ℓ, _, hq1⟩ := hq
      rw [List.mem_flatMap] at hq1
      obtain ⟨s, _, hq2⟩ := hq1
      dsimp only [fTerm] at hq2
      rw [List.mem_map] at hq2
      obtain ⟨m', _, rfl⟩ := hq2
      refine ⟨by change s.1 < (r : ℕ); exact s.2, ?_⟩
      exact ((hw_hom ℓ s).smul _).neg
    · have hsum_fTerm : ∀ (ℓ : Fin (N r)) (s : Fin (r : ℕ)),
          ((fTerm ℓ s).map fun q => q.2 * a₀ q.1).sum =
          -(divPow (u ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN (Fin.zero_le r))⟩) (p ^ s.1) * w ℓ s) := by
        intro ℓ s
        let sIdx : Fin (k + 1) := ⟨s.1, by omega⟩
        have hs_le : sIdx ≤ r := le_of_lt (by change s.1 < (r : ℕ); exact s.2)
        let ℓ_s : Fin (N sIdx) := ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN hs_le)⟩
        dsimp only [fTerm]
        rw [List.map_map, list_finRange_sum]
        have hMinvM := (hM_props sIdx).2.1
        have hu_rec :
            divPow (u ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN (Fin.zero_le r))⟩) (p ^ s.1) =
            ∑ m' : Fin (N sIdx), Minv sIdx ℓ_s m' • a₀ ⟨sIdx, m'⟩ := by
          calc divPow (u ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN (Fin.zero_le r))⟩) (p ^ s.1)
              = ∑ j' : Fin (N sIdx), ((Minv sIdx * M sIdx) ℓ_s j') •
                  divPow (u ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (hN (Fin.zero_le sIdx))⟩) (p ^ (sIdx : ℕ)) := by
                  rw [hMinvM, Finset.sum_eq_single ℓ_s]
                  · simp [sIdx, ℓ_s]
                  · intro j' _ hj'; simp [Ne.symm hj']
                  · intro hnot; exact absurd (Finset.mem_univ ℓ_s) hnot
            _ = ∑ m' : Fin (N sIdx), ∑ j' : Fin (N sIdx), (Minv sIdx ℓ_s m' * M sIdx m' j') •
                  divPow (u ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (hN (Fin.zero_le sIdx))⟩) (p ^ (sIdx : ℕ)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j' _ => by rw [← Finset.sum_smul]; rfl
            _ = ∑ m' : Fin (N sIdx), Minv sIdx ℓ_s m' • a₀ ⟨sIdx, m'⟩ := by
                  refine Finset.sum_congr rfl fun m' _ => ?_
                  simp only [a₀, Finset.smul_sum, smul_smul]
        rw [hu_rec, Finset.sum_mul, ← Finset.sum_neg_distrib]
        change (∑ m' : Fin (N sIdx), (-(Minv sIdx ℓ_s m' • w ℓ s)) * a₀ ⟨sIdx, m'⟩) = _
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [neg_mul, smul_mul_assoc, mul_comm (w ℓ s), ← smul_mul_assoc]
      have hL_sum : (L_ri.map fun q => q.2 * a₀ q.1).sum =
          -(∑ ℓ : Fin (N r), ∑ s : Fin (r : ℕ),
            divPow (u ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN (Fin.zero_le r))⟩) (p ^ s.1) * w ℓ s) := by
        dsimp only [L_ri]
        rw [list_sum_flatMap]
        have hinner : ∀ ℓ : Fin (N r),
            (((List.finRange (r : ℕ)).flatMap (fTerm ℓ)).map (fun q => q.2 * a₀ q.1)).sum =
            ∑ s : Fin (r : ℕ), -(divPow (u ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN (Fin.zero_le r))⟩) (p ^ s.1) * w ℓ s) := by
          intro ℓ
          rw [list_sum_flatMap, list_finRange_sum]
          refine Finset.sum_congr rfl fun s _ => hsum_fTerm ℓ s
        have hmap : ((List.finRange (N r)).map fun ℓ =>
              (((List.finRange (r : ℕ)).flatMap (fTerm ℓ)).map (fun q => q.2 * a₀ q.1)).sum) =
            ((List.finRange (N r)).map fun ℓ =>
              ∑ s : Fin (r : ℕ), -(divPow (u ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (hN (Fin.zero_le r))⟩) (p ^ s.1) * w ℓ s)) :=
          List.map_congr_left fun ℓ _ => hinner ℓ
        rw [hmap, list_finRange_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_neg_distrib]
      rw [hL_sum, sub_neg_eq_add]
      exact eq_add_of_sub_eq' hw_eq
  -- Step 3: `Φ₃` on `(Fin.last k, 0)`
  let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
  obtain ⟨L₃, hL₃, hQend⟩ := hL_ri (Fin.last k) ⟨0, hrk_pos⟩
  have hL₃' : ∀ q ∈ L₃, q.1.1 < Fin.last k ∧ (a₀ q.1).IsHomog (p ^ (q.1.1 : ℕ)) ∧
      q.2.IsHomog (p ^ k - p ^ (q.1.1 : ℕ)) := by
    intro q hq
    obtain ⟨hlt, hhom⟩ := hL₃ q hq
    refine ⟨hlt, ?_, ?_⟩
    · refine sqZeroAlg_isHomog_sum Finset.univ _ _ fun j _ => SqZeroAlg.IsHomog.smul _ ?_
      exact divPow_isHomog _ (p ^ (q.1.1 : ℕ))
    · simpa [Fin.val_last] using hhom
  obtain ⟨Φ₃, h3_wt, h3_inv, h3_conj⟩ :=
    exists_psi_list_conj (p := p) hp hrk_pos a₀ (a₀ g₁) (haTop_hom ⟨0, hrk_pos⟩) L₃ hL₃'
  let a₃ : LayerIdx (k + 1) N → SqZeroAlg L' m := Function.update a₀ g₁ (a_tgt g₁)
  let b₃ : Fin n → SqZeroAlg L' m := Function.update b₁ ⟨0, hrk_pos⟩ (a_tgt g₁ ^ (p - 1))
  have hΦ₃_spec : ∀ x, Φ₃ (genTowerDiff a₀ b₁ (Φ₃.symm x)) = genTowerDiff a₃ b₃ x := by
    intro x
    have hb1_0 : b₁ ⟨0, hrk_pos⟩ = a₀ g₁ ^ (p - 1) := by simp [b₁, aTop, g₁]
    have hb1_ne : ∀ i ≠ ⟨0, hrk_pos⟩, b₁ i = 0 := fun i hi => by simp [b₁, hi]
    have hstep := h3_conj b₁ rfl hb1_0 hb1_ne x
    have hQ_eq : a₀ g₁ - (L₃.map fun q => a₀ q.1 * q.2).sum = a_tgt g₁ := by
      have hcomm : (L₃.map fun q => a₀ q.1 * q.2) = (L₃.map fun q => q.2 * a₀ q.1) :=
        List.map_congr_left fun q _ => mul_comm (a₀ q.1) q.2
      rw [hcomm, ← hQend]
    rw [hQ_eq] at hstep
    exact hstep
  -- Unified layer conversion helper (covers both Step 4 at `Fin.last k` and descending Step 2 for `r < Fin.last k`)
  have hlayer_list : ∀ (r : Fin (k + 1)) (lI : List (Fin (N r))),
      lI.Nodup → (∀ i ∈ lI, (⟨r, i⟩ : LayerIdx (k + 1) N) ≠ g₁) →
      ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
        (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
        (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
        (∀ a : LayerIdx (k + 1) N → SqZeroAlg L' m,
          (∀ e : LayerIdx (k + 1) N, (e.1 < r ∨ ∃ i ∈ lI, e = ⟨r, i⟩) → a e = a₀ e) →
          ∀ x, Φ (genTowerDiff a b₃ (Φ.symm x)) =
            genTowerDiff (fun e => if hmem : ∃ i ∈ lI, e = ⟨r, i⟩ then a_tgt e else a e) b₃ x) := by
    intro r lI
    induction lI with
    | nil =>
      refine fun _ _ => ⟨LinearEquiv.refl L' _, fun _ _ h => h, fun _ _ h => h, fun a _ x => ?_⟩
      refine genTowerDiff_congr (funext fun e => ?_) rfl x
      split_ifs with h
      · obtain ⟨i, hi, _⟩ := h; exact absurd hi List.not_mem_nil
      · rfl
    | cons hd tl ih =>
      intro hnd hne_g1
      obtain ⟨h_hd_notin, h_tl_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihΦ, ih_wt, ih_inv, ih_conj⟩ :=
        ih h_tl_nd (fun i hi => hne_g1 i (List.mem_cons_of_mem hd hi))
      have he1_ne : (⟨r, hd⟩ : LayerIdx (k + 1) N) ≠ g₁ := hne_g1 hd (List.mem_cons_self ..)
      obtain ⟨Lhd, hLhd, hLhd_eq⟩ := hL_ri r hd
      obtain ⟨Φhd, hhd_wt, hhd_inv, hhd_conj⟩ :=
        exists_towerEpsIota_list_conj (p := p) (N := N) hp.two_le hrk_pos ⟨r, hd⟩ he1_ne Lhd hLhd
      refine ⟨Φhd.trans ihΦ,
        fun h x hx => ih_wt h _ (hhd_wt h x hx),
        fun h y hy => hhd_inv h _ (ih_inv h y hy),
        fun a ha_in x => ?_⟩
      have hb3_ne : ∀ i ≠ ⟨0, hrk_pos⟩, b₃ i = 0 := fun i hi => by
        dsimp only [b₃, b₁]; rw [Function.update_of_ne hi, ite_eq_right hi]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        hhd_conj a b₃ hb3_ne (ihΦ.symm x), ih_conj]
      · refine genTowerDiff_congr (funext fun e => ?_) rfl x
        by_cases he_hd : e = ⟨r, hd⟩
        · subst he_hd
          have h_notin : ¬ ∃ i ∈ tl, (⟨r, hd⟩ : LayerIdx (k + 1) N) = ⟨r, i⟩ := by
            rintro ⟨i, hi, heq⟩
            have h2 : hd = i := eq_of_heq (Sigma.ext_iff.mp heq).2
            exact h_hd_notin (h2 ▸ hi)
          have h_in : ∃ i ∈ hd :: tl, (⟨r, hd⟩ : LayerIdx (k + 1) N) = ⟨r, i⟩ :=
            ⟨hd, List.mem_cons_self .., rfl⟩
          rw [dite_neg h_notin, dite_pos h_in, ite_eq_left rfl]
          have ha_hd : a ⟨r, hd⟩ = a₀ ⟨r, hd⟩ := ha_in ⟨r, hd⟩ (Or.inr h_in)
          have hLhd_eq_a : (Lhd.map fun q => q.2 * a q.1) = (Lhd.map fun q => q.2 * a₀ q.1) :=
            List.map_congr_left fun q hq => by
              rw [ha_in q.1 (Or.inl (hLhd q hq).1)]
          rw [ha_hd, hLhd_eq_a, ← hLhd_eq]
        · have h_iff : (∃ i ∈ hd :: tl, e = ⟨r, i⟩) ↔ (∃ i ∈ tl, e = ⟨r, i⟩) := by
            constructor
            · rintro ⟨i, hi, rfl⟩
              rcases List.mem_cons.mp hi with rfl | hitl
              · exact absurd rfl he_hd
              · exact ⟨i, hitl, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              exact ⟨i, List.mem_cons_of_mem hd hi, rfl⟩
          by_cases htl_ex : ∃ i ∈ tl, e = ⟨r, i⟩
          · rw [dite_pos htl_ex, dite_pos (h_iff.mpr htl_ex)]
          · rw [dite_neg htl_ex, dite_neg (fun h => htl_ex (h_iff.mp h)), ite_eq_right he_hd]
      · intro e he
        have he_ne_hd : e ≠ ⟨r, hd⟩ := by
          intro h
          rcases he with hlt | ⟨i, hi, rfl⟩
          · exact ne_of_lt hlt (congrArg Sigma.fst h)
          · have h2 : i = hd := eq_of_heq (Sigma.ext_iff.mp h).2
            exact h_hd_notin (h2 ▸ hi)
        rw [ite_eq_right he_ne_hd]
        refine ha_in e ?_
        rcases he with hlt | ⟨i, hi, rfl⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨i, List.mem_cons_of_mem hd hi, rfl⟩
  -- Step 4: `Φ₄` on `(Fin.last k, i)` for `i ≠ ⟨0, hrk_pos⟩`
  let topRest : List (Fin n) := (List.finRange n).filter (fun i => i ≠ ⟨0, hrk_pos⟩)
  have htopRest_nd : topRest.Nodup := (List.nodup_finRange n).filter _
  have htopRest_ne : ∀ i ∈ topRest, (⟨Fin.last k, i⟩ : LayerIdx (k + 1) N) ≠ g₁ := by
    intro i hi h
    have hi_ne : i ≠ ⟨0, hrk_pos⟩ := by simpa [topRest] using (List.mem_filter.mp hi).2
    exact hi_ne (eq_of_heq (Sigma.ext_iff.mp h).2)
  obtain ⟨Φ₄, h4_wt, h4_inv, h4_conj⟩ := hlayer_list (Fin.last k) topRest htopRest_nd htopRest_ne
  let a₄ : LayerIdx (k + 1) N → SqZeroAlg L' m := fun e =>
    if e.1 = Fin.last k then a_tgt e else a₀ e
  have hΦ₄_spec : ∀ x, Φ₄ (genTowerDiff a₃ b₃ (Φ₄.symm x)) = genTowerDiff a₄ b₃ x := by
    intro x
    have ha3_in : ∀ e : LayerIdx (k + 1) N,
        (e.1 < Fin.last k ∨ ∃ i ∈ topRest, e = ⟨Fin.last k, i⟩) → a₃ e = a₀ e := by
      intro e he
      have he_ne_g1 : e ≠ g₁ := by
        rcases he with hlt | ⟨i, hi, rfl⟩
        · exact fun h => ne_of_lt hlt (congrArg Sigma.fst h)
        · exact htopRest_ne i hi
      exact Function.update_of_ne he_ne_g1 (a_tgt g₁) a₀
    rw [h4_conj a₃ ha3_in x]
    refine genTowerDiff_congr (funext fun e => ?_) rfl x
    dsimp only [a₄]
    split_ifs with hmem he_last he_last2
    · rfl
    · obtain ⟨i, _, rfl⟩ := hmem; exact absurd rfl he_last
    · by_cases he_g1 : e = g₁
      · subst he_g1; exact Function.update_self g₁ (a_tgt g₁) a₀
      · exfalso; apply hmem
        rcases e with ⟨r, i⟩
        dsimp only at he_last2
        subst he_last2
        refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
        exact decide_eq_true fun hi0 => he_g1 (hi0 ▸ rfl)
    · have he_ne_g1 : e ≠ g₁ := fun h => he_last2 (congrArg Sigma.fst h)
      exact Function.update_of_ne he_ne_g1 (a_tgt g₁) a₀
  -- Step 2: `Φ₂` descending over `d ≤ k`
  have hstep2_desc : ∀ d : ℕ, d ≤ k →
      ∃ Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N,
        (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
        (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
        (∀ a : LayerIdx (k + 1) N → SqZeroAlg L' m,
          (∀ e : LayerIdx (k + 1) N, if (e.1 : ℕ) < d then a e = a₀ e else a e = a_tgt e) →
          ∀ x, Φ (genTowerDiff a b₃ (Φ.symm x)) = genTowerDiff a_tgt b₃ x) := by
    intro d
    induction d with
    | zero =>
      refine fun _ => ⟨LinearEquiv.refl L' _, fun _ _ h => h, fun _ _ h => h, fun a ha x => ?_⟩
      refine genTowerDiff_congr (funext fun e => ?_) rfl x
      have h0 := ha e
      rw [ite_eq_right (Nat.not_lt_zero _)] at h0
      exact h0
    | succ d ih =>
      intro hd_le
      have hdk : d < k := hd_le
      let r₀ : Fin (k + 1) := ⟨d, by omega⟩
      have hr0_lt : r₀ < Fin.last k := hdk
      let allLayer := List.finRange (N r₀)
      have hall_ne : ∀ i ∈ allLayer, (⟨r₀, i⟩ : LayerIdx (k + 1) N) ≠ g₁ := by
        intro i _ h
        exact ne_of_lt hr0_lt (congrArg Sigma.fst h)
      obtain ⟨Φr, hr_wt, hr_inv, hr_conj⟩ :=
        hlayer_list r₀ allLayer (List.nodup_finRange _) hall_ne
      obtain ⟨ihΦ, ih_wt, ih_inv, ih_conj⟩ := ih (Nat.le_of_lt hdk)
      refine ⟨Φr.trans ihΦ,
        fun h x hx => ih_wt h _ (hr_wt h x hx),
        fun h y hy => hr_inv h _ (ih_inv h y hy),
        fun a ha x => ?_⟩
      have ha_in : ∀ e : LayerIdx (k + 1) N,
          (e.1 < r₀ ∨ ∃ i ∈ allLayer, e = ⟨r₀, i⟩) → a e = a₀ e := by
        intro e he
        have he_lt : (e.1 : ℕ) < d + 1 := by
          rcases he with hlt | ⟨i, _, rfl⟩
          · exact Nat.lt_succ_of_lt hlt
          · exact Nat.lt_succ_self d
        have h1 := ha e
        rw [ite_eq_left he_lt] at h1
        exact h1
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        hr_conj a ha_in (ihΦ.symm x), ih_conj]
      intro e
      by_cases he_lt : (e.1 : ℕ) < d
      · have h_not_r0 : ¬ ∃ i ∈ allLayer, e = ⟨r₀, i⟩ := by
          rintro ⟨i, _, rfl⟩; exact Nat.lt_irrefl d he_lt
        rw [ite_eq_left he_lt, dite_neg h_not_r0]
        have h1 := ha e
        rw [ite_eq_left (Nat.lt_succ_of_lt he_lt)] at h1
        exact h1
      · rw [ite_eq_right he_lt]
        by_cases he_d : (e.1 : ℕ) = d
        · have h_in : ∃ i ∈ allLayer, e = ⟨r₀, i⟩ := by
            rcases e with ⟨r1, i1⟩
            dsimp only at he_d
            have hr1 : r1 = r₀ := Fin.ext he_d
            subst hr1
            exact ⟨i1, List.mem_finRange i1, rfl⟩
          rw [dite_pos h_in]
        · have h_not_r0 : ¬ ∃ i ∈ allLayer, e = ⟨r₀, i⟩ := by
            rintro ⟨i, _, rfl⟩; exact he_d rfl
          have he_ge : d + 1 ≤ (e.1 : ℕ) := by omega
          rw [dite_neg h_not_r0]
          have h1 := ha e
          rw [ite_eq_right (Nat.not_lt_of_ge he_ge)] at h1
          exact h1
  obtain ⟨Φ₂, h2_wt, h2_inv, h2_conj⟩ := hstep2_desc k (le_refl k)
  have ha4_cond : ∀ e : LayerIdx (k + 1) N, if (e.1 : ℕ) < k then a₄ e = a₀ e else a₄ e = a_tgt e := by
    intro e
    dsimp only [a₄]
    by_cases hlt : (e.1 : ℕ) < k
    · have hne : e.1 ≠ Fin.last k := Fin.ne_of_lt hlt
      rw [ite_eq_left hlt, ite_eq_right hne]
    · have heq : e.1 = Fin.last k := by
        ext; change (e.1 : ℕ) = k; have := Nat.le_of_lt_succ e.1.isLt; omega
      rw [ite_eq_right hlt, ite_eq_left heq]
  -- Compose Φ := Φ₀ ∘ ... -> wait: `(Φ₀.trans Φ₁ ...)` applies `Φ₀` first and `Φ₂` last!
  let Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N :=
    Φ₀.trans (Φ₁.trans (Φ₃.trans (Φ₄.trans Φ₂)))
  refine ⟨Φ,
    fun h x hx => h2_wt h _ (h4_wt h _ (h3_wt h _ (h1_wt h _ (h0_wt h x hx)))),
    fun h y hy => h0_inv h _ (h1_inv h _ (h3_inv h _ (h4_inv h _ (h2_inv h y hy)))),
    fun x => ?_⟩
  simp only [Φ, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  rw [hΦ₀_spec]
  rw [h1_conj a₀ b₀ (Φ₃.symm (Φ₄.symm (Φ₂.symm x)))]
  have hb1_fun : (fun l => b₀ l + (L₁.map fun q =>
      (if l = q.2.1 then q.2.2 * a₀ ⟨Fin.last k, q.1⟩ else 0) -
      (if l = q.1 then q.2.2 * a₀ ⟨Fin.last k, q.2.1⟩ else 0)).sum) = b₁ := funext hb₁_eq
  rw [hb1_fun, hΦ₃_spec, hΦ₄_spec, h2_conj a₄ ha4_cond x]
  refine genTowerDiff_congr rfl (funext fun i => ?_) x
  have h1 : b₃ i = (if i = ⟨0, hrk_pos⟩ then 1 else 0) • a_tgt g₁ ^ (p - 1) := by
    dsimp only [b₃, b₁]
    by_cases hi : i = ⟨0, hrk_pos⟩
    · subst hi; rw [Function.update_self, ite_eq_left rfl, one_smul]
    · rw [Function.update_of_ne hi, ite_eq_right hi, ite_eq_right hi, zero_smul]
  rw [h1]
  by_cases hi : i = ⟨0, hrk_pos⟩
  · subst hi; simp [a_tgt, g₁, Fin.val_last]
  · simp [hi]

/-- **Lemma `lem:conj`** (Full Universal Multi-Step Fiber Conjugation):
    Given `hli : LinearIndependent L' u` and `hβ : ∃ i, β i ≠ 0`, returns the adapted
    nested basis `(v', P, Q, N_out, u_out)` together with the weight-preserving conjugation `Φ`
    taking `towerDiff p k hN u (fun i => (β i) ^ (p ^ (k + 1)))` to
    `towerDiff p k hN v' (fun i => if i = ⟨0, hrk_pos⟩ then 1 else 0)`. -/
theorem universal_fiber_conjugation {p k m m' : ℕ} [CharP L' p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (hli : LinearIndependent L' u)
    (β : Fin (N (Fin.last k)) → L') (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin (N (Fin.last k)),
      β i * u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S}) :
    ∃ (hrk_pos : 0 < N (Fin.last k))
      (v' : Fin (N 0) → Fin m → L')
      (isIn : Fin (N 0) → Bool)
      (N_out : Fin (k + 1) → ℕ)
      (hN_out : Antitone N_out)
      (u_out : Fin (N_out 0) → Fin m' → L')
      (Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N),
      v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ =
        (fun a => ∑ i : Fin (N (Fin.last k)),
          β i * u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a) ∧
      isIn ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ = true ∧
      LinearIndependent L' v' ∧
      (∀ i : Fin (N 0), isIn i = true → ∀ a, a ∉ S → v' i a = 0) ∧
      (∀ r : Fin (k + 1), N_out r =
        (Finset.univ.filter (fun j : Fin (N r) =>
          isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false)).card) ∧
      LinearIndependent L' u_out ∧
      (∀ (r : Fin (k + 1)),
        rowSpace (Matrix.of (layerPrefix hN_out u_out r)) =
          Submodule.map (projOut eI) (layerSpace hN u r)) ∧
      (∃ outEmb : Fin (N_out 0) ↪o Fin (N 0),
        (∀ idx : Fin (N_out 0), isIn (outEmb idx) = false) ∧
        (∀ r (idx : Fin (N_out r)),
          (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) < N r) ∧
        (∀ r (j : Fin (N r)),
          isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false →
          ∃ idx : Fin (N_out r),
            (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) = j.1) ∧
        (∀ idx : Fin (N_out 0), u_out idx = projOut eI (v' (outEmb idx)))) ∧
      (∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x)) ∧
      (∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y)) ∧
      (∀ x : TowerMod L' m (k + 1) N,
        Φ (towerDiff p k hN u (fun i => (β i) ^ (p ^ (k + 1))) (Φ.symm x)) =
          towerDiff p k hN v' (fun i => if i = ⟨0, hrk_pos⟩ then 1 else 0) x) := by
  obtain ⟨hrk_pos, v', isIn, P, Q, N_out, hN_out, u_out,
    hv0, his0, hv_li, hv_eq, hu_eq, hPQ, hQP, hPb, hQb, hP0, hv_supp, hN_out_eq, hu_out_li, hu_out_span,
    outEmb, houtEmb_false, houtEmb_prefix, houtEmb_surj, hu_out_eq⟩ :=
    exists_adapted_nested_basis hN u hli β hβ S hS eI
  obtain ⟨Φ, hΦ_wt, hΦ_inv, hΦ_conj⟩ :=
    universal_fiber_conjugation_of_adapted hp hN u β hrk_pos v' P Q hv_eq hu_eq hPQ hQP hPb hQb hP0
  exact ⟨hrk_pos, v', isIn, N_out, hN_out, u_out, Φ,
    hv0, his0, hv_li, hv_supp, hN_out_eq, hu_out_li, hu_out_span,
    ⟨outEmb, houtEmb_false, houtEmb_prefix, houtEmb_surj, hu_out_eq⟩,
    hΦ_wt, hΦ_inv, hΦ_conj⟩

lemma tCohomVanishes_of_conj {p k m : ℕ} {N : Fin (k + 1) → ℕ}
    {D₁ D₂ : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N}
    (Φ : TowerMod L' m (k + 1) N ≃ₗ[L'] TowerMod L' m (k + 1) N)
    (hΦ_wt : ∀ h x, IsTWeight p k h x → IsTWeight p k h (Φ x))
    (hΦ_inv : ∀ h y, IsTWeight p k h y → IsTWeight p k h (Φ.symm y))
    (hΦ_conj : ∀ x, Φ (D₁ (Φ.symm x)) = D₂ x)
    {h : ℤ} (hvan : TCohomVanishes p k D₂ h) :
    TCohomVanishes p k D₁ h := by
  intro x ⟨hx_wt, hx_cyc⟩
  have hy_wt : IsTWeight p k h (Φ x) := hΦ_wt h x hx_wt
  have hy_cyc : D₂ (Φ x) = 0 := by
    rw [← hΦ_conj (Φ x), Φ.symm_apply_apply, hx_cyc, map_zero]
  obtain ⟨z, hz_wt, hz_eq⟩ := hvan (Φ x) ⟨hy_wt, hy_cyc⟩
  refine ⟨Φ.symm z, hΦ_inv _ z hz_wt, ?_⟩
  apply Φ.injective
  have h1 : Φ (D₁ (Φ.symm z)) = D₂ z := hΦ_conj z
  rw [h1, hz_eq]

end UniversalConj

end FiberConjugation

end AdditiveBases.PrimePower




