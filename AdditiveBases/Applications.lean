module

/-
  AdditiveBases/Applications.lean
  Main public theorems of "Additive bases over prime fields via a weighted Koszul complex":
  - Theorem 1 (`theorem1_additive_basis` and `theorem1_prescribed_coefficients`):
    For every prime `p` (including `p = 2`) and `n ≥ 1`, deleting at most `p - 1` occurrences
    from the multiset union of `2p - 2` linear bases of `𝔽_p^n` leaves an additive basis of size
    `n(p - 1)` that stays an additive basis under arbitrary individual nonzero rescalings.
  - Corollary 8 (`corollary8_list_version`) and its explicit consequences:
    * `corollary8_kb_bases`: `k` bases with lists of size `≥ b + 1` whenever `kb ≥ 2(p - 1)`
    * `corollary8_p_sub_one_bases_three_lists`: `p - 1` bases with arbitrary 3-element lists (odd `p`)
    * `corollary8_three_bases_p_ge_five`: `3` bases with lists of size `1 + ⌈2(p - 1)/3⌉` (`p ≥ 5`)
    * `corollary8_three_bases_nonzero`: `3` bases represent every vector with all-nonzero coefficients (`p ≥ 5`).
-/
public import AdditiveBases.Theorem2
public import AdditiveBases.Nullstellensatz

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

/-! ### Theorem 1: Additive bases from `2p - 2` linear bases with `≤ p - 1` deletions -/

/-- **Theorem 1** (p. 1 of the paper): Let `p` be prime and `n ≥ 1`. From the multiset union
    of any `2p - 2` linear bases of `𝔽_p^n`, delete at most `p - 1` arbitrary occurrences.
    The remaining multiset contains an additive basis of size `n(p - 1)` that stays an
    additive basis under arbitrary individual nonzero rescalings. -/
theorem theorem1_additive_basis {p n m : ℕ} (hp : p.Prime) (_hn : 1 ≤ n)
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1)
    (e : Fin m ≃
      {q : Fin (2 * p - 2) × Fin n //
        q ∈ (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del}) :
    ∃ J : Finset (Fin m), J.card = n * (p - 1) ∧
      ∀ c : Fin m → ZMod p, (∀ j ∈ J, c j ≠ 0) →
        IsAdditiveBasis (fun j => c j • B (e j).1.1 (e j).1.2) J := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact theorem1_p_eq_two B hB del hdel e
  · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    obtain ⟨hli, hBU⟩ := bases_deletion_support_cond B hB del hdel e
    have hprod : prodPow p (fun i j => B (e j).1.1 (e j).1.2 i) ≠ 0 :=
      theorem2_product_nonzero hp hp_gt2 (fun i j => B (e j).1.1 (e j).1.2 i) hli hBU
    exact theorem1_from_product hp (fun j => B (e j).1.1 (e j).1.2) hprod

/-- **Theorem 1 (index-free multiset form)**: From the multiset union of any `2p - 2` linear bases
    of `𝔽_p^n` with any `del` of size `≤ p - 1` deleted, there exists a subset `J` of remaining
    occurrences (`Disjoint J del`) of size `n(p - 1)` that stays an additive basis under arbitrary
    individual nonzero rescalings. -/
theorem theorem1_additive_basis_multiset {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1) :
    ∃ J : Finset (Fin (2 * p - 2) × Fin n),
      Disjoint J del ∧ J.card = n * (p - 1) ∧
      ∀ c : Fin (2 * p - 2) × Fin n → ZMod p, (∀ q ∈ J, c q ≠ 0) →
        ∀ y : Fin n → ZMod p, ∃ I ⊆ J, ∑ q ∈ I, c q • B q.1 q.2 = y := by
  let rem := (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ del
  let m := Fintype.card {q : Fin (2 * p - 2) × Fin n // q ∈ rem}
  let e : Fin m ≃ {q : Fin (2 * p - 2) × Fin n // q ∈ rem} :=
    (Fintype.equivFin {q : Fin (2 * p - 2) × Fin n // q ∈ rem}).symm
  obtain ⟨J₀, hJ₀_card, hJ₀⟩ := theorem1_additive_basis hp hn B hB del hdel e
  have hinj : Function.Injective (fun j : Fin m => (e j).1) :=
    fun j₁ j₂ h => e.injective (Subtype.ext h)
  let J : Finset (Fin (2 * p - 2) × Fin n) := J₀.image fun j => (e j).1
  refine ⟨J, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hqJ hqdel
    rcases Finset.mem_image.mp hqJ with ⟨j, _, rfl⟩
    exact (Finset.mem_sdiff.mp (e j).2).2 hqdel
  · rw [Finset.card_image_of_injective _ hinj, hJ₀_card]
  · intro c hc y
    obtain ⟨I₀, hI₀sub, hI₀sum⟩ :=
      hJ₀ (fun j => c (e j).1) (fun j hj => hc _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)) y
    refine ⟨I₀.image (fun j => (e j).1), Finset.image_subset_image hI₀sub, ?_⟩
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    exact hI₀sum

/-- **Prescribed coefficients remark** (p. 1, right after Theorem 1):
    In the multiset union of any `2p - 2` linear bases of `𝔽_p^n`, for any set `S` of at most
    `p - 1` occurrences with prescribed coefficients in `{0, 1}` (given as a subset `S₁ ⊆ S`
    of occurrences forced to have coefficient `1`), every `y ∈ 𝔽_p^n` is achieved by a subset
    sum agreeing with the prescription on `S`. -/
theorem theorem1_prescribed_coefficients {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (S S₁ : Finset (Fin (2 * p - 2) × Fin n))
    (hS : S.card ≤ p - 1) (hS₁ : S₁ ⊆ S) :
    ∀ y : Fin n → ZMod p,
      ∃ T : Finset (Fin (2 * p - 2) × Fin n),
        T ∩ S = S₁ ∧ ∑ q ∈ T, B q.1 q.2 = y := by
  let rem := (Finset.univ : Finset (Fin (2 * p - 2) × Fin n)) \ S
  let m := Fintype.card {q : Fin (2 * p - 2) × Fin n // q ∈ rem}
  let e : Fin m ≃ {q : Fin (2 * p - 2) × Fin n // q ∈ rem} :=
    (Fintype.equivFin {q : Fin (2 * p - 2) × Fin n // q ∈ rem}).symm
  obtain ⟨J, _, hJ⟩ := theorem1_additive_basis hp hn B hB S hS e
  have : Fact p.Prime := ⟨hp⟩
  have hJ1 := hJ (fun _ => (1 : ZMod p)) (fun _ _ => one_ne_zero)
  intro y
  obtain ⟨I, _, hIy⟩ := hJ1 (y - ∑ q ∈ S₁, B q.1 q.2)
  let I' : Finset (Fin (2 * p - 2) × Fin n) := I.image fun j => (e j).1
  have hdisj : Disjoint I' S := by
    rw [Finset.disjoint_left]
    intro q hqI' hqS
    rcases Finset.mem_image.mp hqI' with ⟨j, _, rfl⟩
    exact (Finset.mem_sdiff.mp (e j).2).2 hqS
  have hdisj1 : Disjoint I' S₁ := Disjoint.mono_right hS₁ hdisj
  refine ⟨I' ∪ S₁, ?_, ?_⟩
  · ext q
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hqI' | hqS₁, hqS⟩
      · exact absurd hqS (Finset.disjoint_left.mp hdisj hqI')
      · exact hqS₁
    · intro hqS₁
      exact ⟨Or.inr hqS₁, hS₁ hqS₁⟩
  · rw [Finset.sum_union hdisj1]
    have hsumI' : ∑ q ∈ I', B q.1 q.2 = y - ∑ q ∈ S₁, B q.1 q.2 := by
      have hinj : Function.Injective (fun j : Fin m => (e j).1) :=
        fun j₁ j₂ h => e.injective (Subtype.ext h)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      simpa only [one_smul] using hIy
    rw [hsumI', sub_add_cancel]

/-! ### Corollary 8: Arbitrary coefficient lists and its explicit consequences -/

/-- **Corollary 8** (Section 8, p. 6): Let `a₁, ..., aₘ ∈ 𝔽_p^n` for odd prime `p`. Give each `a_j`
    a nonempty list `X_j ⊆ 𝔽_p` of allowed coefficients with `c_j = |X_j| - 1`. If every nonzero
    subspace `V` of linear functionals satisfies `∑_{a_j ∉ V^⊥} c_j ≥ (2 dim V - 1)(p - 1)`,
    then `∑_j X_j a_j = 𝔽_p^n`. -/
theorem corollary8_list_version {p n m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (a : Fin m → (Fin n → ZMod p))
    (X : Fin m → Finset (ZMod p))
    (hX : ∀ j : Fin m, (X j).Nonempty)
    (hcond : ∀ V : Submodule (ZMod p) (Fin n → ZMod p), V ≠ ⊥ →
      (2 * Module.finrank (ZMod p) V - 1) * (p - 1) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∃ v ∈ V, ∑ i : Fin n, v i * a j i ≠ 0),
          ((X j).card - 1)) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin m → ZMod p, (∀ j : Fin m, x j ∈ X j) ∧ ∑ j : Fin m, x j • a j = y := by
  have : Fact p.Prime := ⟨hp⟩
  let Idx := Σ j : Fin m, Fin ((X j).card - 1)
  let m' : ℕ := Fintype.card Idx
  let e : Fin m' ≃ Idx := (Fintype.equivFin Idx).symm
  obtain ⟨hli, hBU⟩ := list_support_cond a X e (fun V hV => by convert hcond V hV)
  have hprod : prodPow p (fun i q => a (e q).1 i) ≠ 0 :=
    theorem2_product_nonzero hp hp2 (fun i q => a (e q).1 i) hli hBU
  exact corollary8_from_product hp a X hX e hprod

/-- **Section 8 criterion for `k` bases and lists of size `≥ b + 1`**:
    For odd prime `p`, `k` linear bases of `𝔽_p^n`, and coefficient lists of size at least `b + 1`
    with `k * b ≥ 2 * (p - 1)`, the list sum fills `𝔽_p^n`. -/
theorem corollary8_kb_bases {p n k b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (B : Fin k → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin k, LinearIndependent (ZMod p) (B t))
    (X : Fin k × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin k × Fin n, b + 1 ≤ (X q).card)
    (hkb : 2 * (p - 1) ≤ k * b) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin k × Fin n → ZMod p,
        (∀ q : Fin k × Fin n, x q ∈ X q) ∧
        ∑ q : Fin k × Fin n, x q • B q.1 q.2 = y := by
  have : Fact p.Prime := ⟨hp⟩
  let m := Fintype.card (Fin k × Fin n)
  let e : Fin m ≃ Fin k × Fin n := (Fintype.equivFin (Fin k × Fin n)).symm
  have hne : ∀ j : Fin m, (X (e j)).Nonempty := fun j =>
    Finset.card_pos.mp (by have := hX (e j); omega)
  have hcond := fun V hV => kb_bases_list_cond_fin B hB X hX hkb e V hV
  intro y
  obtain ⟨x, hxmem, hxsum⟩ := corollary8_list_version hp hp2
    (fun j => B (e j).1 (e j).2) (fun j => X (e j)) hne (fun V hV => by convert hcond V hV) y
  refine ⟨fun q => x (e.symm q), fun q => by simpa using hxmem (e.symm q), ?_⟩
  rw [← hxsum]
  exact (Fintype.sum_equiv e _ _ fun j => by simp).symm

/-- **Abstract & Section 8**: For odd prime `p`, `p - 1` linear bases of `𝔽_p^n` with arbitrary
    3-element coefficient lists fill `𝔽_p^n`. -/
theorem corollary8_p_sub_one_bases_three_lists {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (B : Fin (p - 1) → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin (p - 1), LinearIndependent (ZMod p) (B t))
    (X : Fin (p - 1) × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin (p - 1) × Fin n, 3 ≤ (X q).card) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin (p - 1) × Fin n → ZMod p,
        (∀ q : Fin (p - 1) × Fin n, x q ∈ X q) ∧
        ∑ q : Fin (p - 1) × Fin n, x q • B q.1 q.2 = y :=
  corollary8_kb_bases hp hp2 B hB X hX (p_sub_one_bases_three_lists_bound p)

/-- **Section 8**: For prime `p ≥ 5`, `3` linear bases of `𝔽_p^n` with arbitrary lists of size
    `1 + ⌈2(p - 1)/3⌉` fill `𝔽_p^n`. -/
theorem corollary8_three_bases_p_ge_five {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (B : Fin 3 → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin 3, LinearIndependent (ZMod p) (B t))
    (X : Fin 3 × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin 3 × Fin n, (2 * (p - 1) + 2) / 3 + 1 ≤ (X q).card) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin 3 × Fin n → ZMod p,
        (∀ q : Fin 3 × Fin n, x q ∈ X q) ∧
        ∑ q : Fin 3 × Fin n, x q • B q.1 q.2 = y :=
  corollary8_kb_bases hp (by omega) B hB X hX (three_bases_ceil_bound hp5).1

/-- **Section 8 (three-basis nonzero representation for `p ≥ 5`)**:
    For prime `p ≥ 5` and any `3` linear bases of `𝔽_p^n`, every `y ∈ 𝔽_p^n` is represented
    using all occurrences with nonzero coefficients. -/
theorem corollary8_three_bases_nonzero {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (B : Fin 3 → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin 3, LinearIndependent (ZMod p) (B t)) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin 3 × Fin n → ZMod p,
        (∀ q : Fin 3 × Fin n, x q ≠ 0) ∧
        ∑ q : Fin 3 × Fin n, x q • B q.1 q.2 = y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y, hYnz, hYcard⟩ := exists_nonzero_list_three_bases hp5
  intro y
  obtain ⟨x, hxY, hxsum⟩ := corollary8_three_bases_p_ge_five hp hp5 B hB
    (fun _ => Y) (fun _ => by omega) y
  exact ⟨x, fun q => hYnz (x q) (hxY q), hxsum⟩

end AdditiveBases
