module

/-
  PrimePower/Main.lean
  Main theorems and corollaries of `Additive_Bases_Complete.pdf`:
  ("Additive bases in finite abelian p-groups via weighted Koszul complexes")

  - Theorem 2 (`theorem_main_pgroup`, `theorem_main_pgroup_equiv`):
    For any finite abelian `p`-group `G` of exponent `q = p^k` (`k ≥ 1`) and nilpotency degree
    `N_G = ∑ (p^{s_i} - 1)`, deleting at most `q - 1` elements from `2q + q/p - 3` direct-sum
    bases leaves a multiset containing a subset `J` of size `N_G` that yields a nonzero
    group-ring certificate `∏_{a ∈ J} ([v'_a] - 1) = c Σ_G` (`c ≠ 0` in `𝔽_p[G]`) and an
    additive basis for every perturbation `v'_a = λ_a v_a + p w_a` (`p ∤ λ_a`, `w_a ∈ G`).
  - Theorem 1 (`theorem_prime_field`):
    Prime-field specialization (`q = p`): `2p - 2` linear bases of `𝔽_p^n` with `≤ p - 1`
    deletions (and prescribed `{0, 1}` coefficients), proved uniformly for all primes `p`.
  - Corollary 3 (`corollary_all_prime_powers`, `single_basis_zmod2`, `prop_lower_bound`):
    `q ≤ c(q) ≤ 2q + q/p - 3` for every prime power `q = p^k ≥ 3`, and `c(2) = 1`.
  - Corollary 13 (`corollary_lists_prime_field`):
    Arbitrary coefficient lists over `𝔽_p` (`p ≥ 2`, including `p = 2`) under the weighted
    support condition `∑_{a_j ∉ V⊥} (|X_j| - 1) ≥ (2 dim V - 1)(p - 1)`.
  - Corollary 14 (`corollary_p_sub_one_combinations`, `corollary_p_sub_one_lower_bound`):
    `(p - 1)`-bounded combinations from `K_B = 2(p^k - 1)/(p - 1) + (p^{k-1} - 1)/(p - 1)`
    direct-sum bases with `≤ Δ_B = (p^k - 1)/(p - 1)` deletions, and `K_alg(p^2) ≥ p + 2`.
-/
public import PrimePower.Nonvanishing
public import PrimePower.GroupRing
public import AdditiveBases.Nullstellensatz
public import AdditiveBases.Applications

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases.PrimePower

/-! ### Section 1: Antitone sorting of level exponents and `PGroupModel` reindexing -/

section AntitoneSort

private def consPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (τ i).succ)
  invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
  left_inv x := by
    induction x using Fin.cases with
    | zero => simp
    | succ i => simp
  right_inv x := by
    induction x using Fin.cases with
    | zero => simp
    | succ i => simp

lemma exists_antitone_perm : ∀ {N₁ : ℕ} (lvl : Fin N₁ → ℕ),
    ∃ σ : Equiv.Perm (Fin N₁), Antitone (lvl ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun a _ _ => Fin.elim0 a⟩
  | N₁ + 1, lvl => by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N₁ + 1)))
        lvl Finset.univ_nonempty
      let τ0 : Equiv.Perm (Fin (N₁ + 1)) := Equiv.swap 0 i0
      let lvl' : Fin N₁ → ℕ := fun i => lvl (τ0 i.succ)
      obtain ⟨τ1, hτ1⟩ := exists_antitone_perm lvl'
      refine ⟨τ0 * consPerm τ1, ?_⟩
      intro a b hab
      induction a using Fin.cases with
      | zero =>
          simp only [Function.comp_apply, Equiv.Perm.mul_apply, consPerm, Equiv.coe_fn_mk,
            Fin.cases_zero, τ0, Equiv.swap_apply_left]
          exact hi0 _ (Finset.mem_univ _)
      | succ i =>
          induction b using Fin.cases with
          | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos i))
          | succ j =>
              have hij : i ≤ j := Fin.succ_le_succ_iff.mp hab
              simp only [Function.comp_apply, Equiv.Perm.mul_apply, consPerm, Equiv.coe_fn_mk,
                Fin.cases_succ]
              exact hτ1 hij

private lemma zmodCast_add {p a b : ℕ} (h : a = b) (x y : ZMod (p ^ a)) :
    cast (congrArg (fun k => ZMod (p ^ k)) h) (x + y) =
      cast (congrArg (fun k => ZMod (p ^ k)) h) x +
      cast (congrArg (fun k => ZMod (p ^ k)) h) y := by
  subst h; rfl

private lemma pgroup_cast_left {p N₁ : ℕ} {lvl : Fin N₁ → ℕ} {σ : Equiv.Perm (Fin N₁)}
    (x : ∀ j, ZMod (p ^ lvl (σ j))) {k₁ k₂ : Fin N₁} (hk : k₁ = k₂)
    (hlvl : lvl (σ k₁) = lvl (σ k₂)) :
    cast (congrArg (fun k => ZMod (p ^ k)) hlvl) (x k₁) = x k₂ := by
  subst hk; rfl

private lemma pgroup_cast_right {p N₁ : ℕ} {lvl : Fin N₁ → ℕ}
    (y : ∀ i, ZMod (p ^ lvl i)) {i₁ i₂ : Fin N₁} (hi : i₁ = i₂)
    (hlvl : lvl i₁ = lvl i₂) :
    cast (congrArg (fun k => ZMod (p ^ k)) hlvl) (y i₁) = y i₂ := by
  subst hi; rfl

/-- Reindexing equivalence `PGroupModel p (lvl ∘ σ) ≃+ PGroupModel p lvl`. -/
def pgroupModelCongr (p : ℕ) {N₁ : ℕ} (lvl : Fin N₁ → ℕ) (σ : Equiv.Perm (Fin N₁)) :
    PGroupModel p (lvl ∘ σ) ≃+ PGroupModel p lvl where
  toFun x i :=
    cast (congrArg (fun k => ZMod (p ^ k)) (congrArg lvl (σ.apply_symm_apply i))) (x (σ.symm i))
  invFun y j := y (σ j)
  left_inv x := by
    ext j
    dsimp only
    exact pgroup_cast_left x (σ.symm_apply_apply j) (congrArg lvl (σ.apply_symm_apply (σ j)))
  right_inv y := by
    ext i
    dsimp only
    exact pgroup_cast_right y (σ.apply_symm_apply i) (congrArg lvl (σ.apply_symm_apply i))
  map_add' x y := by
    ext i
    exact zmodCast_add (congrArg lvl (σ.apply_symm_apply i)) (x (σ.symm i)) (y (σ.symm i))

/-- Transfer `IsDirectSumBasis` along an `AddEquiv`. -/
lemma isDirectSumBasis_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] {N₁ : ℕ}
    (φ : G ≃+ H) {v : Fin N₁ → G} (hv : IsDirectSumBasis v) :
    IsDirectSumBasis (fun a => φ (v a)) := by
  rcases hv with ⟨d, hd, ψ, hψ⟩
  refine ⟨d, hd, ψ.trans φ, fun a => ?_⟩
  simp [hψ a]

/-- Transport an additive basis and group-ring certificate across an `AddEquiv`. -/
lemma additive_basis_cert_of_equiv {G H : Type*} [Fintype G] [AddCommGroup G]
    [Fintype H] [AddCommGroup H] {p m : ℕ} (φ : G ≃+ H)
    {v : Fin m → G} {J : Finset (Fin m)} {c : ZMod p}
    (hprod : ∏ a ∈ J, (AddMonoidAlgebra.single (v a) (1 : ZMod p) - 1) = c • sigmaG G p)
    (hbas : ∀ y : G, ∃ I ⊆ J, ∑ a ∈ I, v a = y) :
    ∏ a ∈ J, (AddMonoidAlgebra.single (φ (v a)) (1 : ZMod p) - 1) = c • sigmaG H p ∧
      ∀ y : H, ∃ I ⊆ J, ∑ a ∈ I, φ (v a) = y := by
  let Φ : AddMonoidAlgebra (ZMod p) G →+* AddMonoidAlgebra (ZMod p) H :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod p) φ.toAddMonoidHom
  have hΦ_smul : ∀ (r : ZMod p) (x : AddMonoidAlgebra (ZMod p) G), Φ (r • x) = r • Φ x := by
    intro r x
    have : r • x = algebraMap (ZMod p) _ r * x := Algebra.smul_def r x
    rw [this, map_mul]
    have halg : Φ (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G) r) =
        algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) H) r := by
      simp only [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, Φ,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
    rw [halg, ← Algebra.smul_def]
  have hΦ_single : ∀ g : G, Φ (AddMonoidAlgebra.single g (1 : ZMod p)) =
      AddMonoidAlgebra.single (φ g) (1 : ZMod p) := fun g => by
    simp [Φ]
  have hΦ_sigma : Φ (sigmaG G p) = sigmaG H p := by
    simp only [sigmaG, map_sum, hΦ_single]
    exact Fintype.sum_equiv φ.toEquiv _ _ fun _ => rfl
  refine ⟨?_, ?_⟩
  · have hmap := congrArg Φ hprod
    rw [map_prod, hΦ_smul, hΦ_sigma] at hmap
    refine Eq.trans ?_ hmap
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, map_one, hΦ_single]
  · intro y
    obtain ⟨I, hIJ, hI⟩ := hbas (φ.symm y)
    refine ⟨I, hIJ, ?_⟩
    rw [← map_sum, hI, φ.apply_symm_apply]

end AntitoneSort

/-! ### Section 2: Direct-sum bases mod `p`, layer cutoffs, and `Bk` deletion bounds -/

section DeletionBounds

/-- A direct-sum basis of `PGroupModel p lvl` (`∀ i, 1 ≤ lvl i`) reduces modulo `p` to a
    linear basis of `𝔽_p^{N₁}`. -/
lemma directSumBasis_modP_li {p N₁ : ℕ} (hp : p.Prime) {lvl : Fin N₁ → ℕ}
    (hlvl : ∀ i, 1 ≤ lvl i) {v : Fin N₁ → PGroupModel p lvl} (hv : IsDirectSumBasis v) :
    LinearIndependent (ZMod p) (fun a => modPReduction hp hlvl (v a)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hspan : Submodule.span (ZMod p) (Set.range (fun a => modPReduction hp hlvl (v a))) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨y, hy⟩ := modPReduction_surjective hp hlvl w
    rcases hv with ⟨d, hd, φ, hφ⟩
    have hz : φ.symm y = ∑ a : Fin N₁, (φ.symm y a).val • Pi.single a (1 : ZMod (d a)) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · have : NeZero (d j) := ⟨by have := hd j; omega⟩
        simp [nsmul_eq_mul]
      · intro a _ haj
        simp [Pi.single_eq_of_ne (Ne.symm haj)]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hy_eq : y = ∑ a : Fin N₁, (φ.symm y a).val • v a := by
      calc
        y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
        _ = φ (∑ a : Fin N₁, (φ.symm y a).val • Pi.single a (1 : ZMod (d a))) := congrArg φ hz
        _ = ∑ a : Fin N₁, (φ.symm y a).val • φ (Pi.single a (1 : ZMod (d a))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => map_nsmul φ _ _
        _ = ∑ a : Fin N₁, (φ.symm y a).val • v a := by simp_rw [hφ]
    have hw_eq : w = ∑ a : Fin N₁, ((φ.symm y a).val : ZMod p) • modPReduction hp hlvl (v a) := by
      conv_lhs => rw [← hy, hy_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact linIndep_of_span_top (Module.finrank_fin_fun (ZMod p))
    (fun a => modPReduction hp hlvl (v a)) hspan

/-- For an antitone tuple `lvl : Fin N₁ → ℕ`, the count `N j = #{i | j < lvl i}` satisfies
    `i < N j ↔ j < lvl i`. -/
lemma antitone_cutoff_iff {N₁ : ℕ} {lvl : Fin N₁ → ℕ} (hlvl : Antitone lvl) (j : ℕ) (i : Fin N₁) :
    (i : ℕ) < (Finset.univ.filter fun x : Fin N₁ => j < lvl x).card ↔ j < lvl i := by
  set S : Finset (Fin N₁) := Finset.univ.filter fun x : Fin N₁ => j < lvl x
  have hdown : ∀ {a b : Fin N₁}, a ∈ S → b ≤ a → b ∈ S := by
    intro a b ha hba
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, lt_of_lt_of_le ha.2 (hlvl hba)⟩
  constructor
  · intro hi
    by_contra hiS
    have hsub : S ⊆ Finset.univ.filter (fun x : Fin N₁ => (x : ℕ) < (i : ℕ)) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      have hix : i ≤ x := Fin.le_def.mpr (not_lt.mp hle)
      exact hiS (Finset.mem_filter.mp (hdown hx hix)).2
    have hcard : S.card ≤ (Finset.univ.filter fun x : Fin N₁ => (x : ℕ) < (i : ℕ)).card :=
      Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter fun x : Fin N₁ => (x : ℕ) < (i : ℕ)).card = (i : ℕ) := by
      conv_rhs => rw [← Finset.card_range (i : ℕ)]
      refine Finset.card_bij (fun x _ => (x : ℕ)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq; exact Fin.ext heq
      · intro t ht
        have ht_lt : t < i.1 := Finset.mem_range.mp ht
        exact ⟨⟨t, lt_trans ht_lt i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_lt⟩, rfl⟩
    rw [hlt_card] at hcard
    omega
  · intro hi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hsub : Finset.univ.filter (fun x : Fin N₁ => (x : ℕ) ≤ (i : ℕ)) ⊆ S := by
      intro x hx
      exact hdown hiS (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hx).2)
    have hle_card : (Finset.univ.filter fun x : Fin N₁ => (x : ℕ) ≤ (i : ℕ)).card ≤ S.card :=
      Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun x : Fin N₁ => (x : ℕ) ≤ (i : ℕ)).card = (i : ℕ) + 1 := by
      rw [← Finset.card_range ((i : ℕ) + 1)]
      refine Finset.card_bij (fun x _ => (x : ℕ)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
      · intro x₁ _ x₂ _ heq; exact Fin.ext heq
      · intro t ht
        have ht_le : t ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        exact ⟨⟨t, Nat.lt_of_le_of_lt ht_le i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_le⟩, rfl⟩
    omega

lemma sum_A_coeff_add_E_coeff (p r : ℕ) :
    ∑ j : Fin (r + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) =
      2 * (p ^ (r + 1) : ℤ) + (p ^ r : ℤ) - 3 := by
  rw [Finset.sum_add_distrib, sum_E_coeff p r]
  have hA : ∑ j : Fin (r + 1), A_coeff p (j : ℕ) = 2 * ((p ^ (r + 1) : ℤ) - 1) := by
    induction r with
    | zero => simp [A_coeff]
    | succ r ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        unfold A_coeff
        ring
  rw [hA]
  ring

private lemma row_linIndep_of_submatrix_col_linIndep {F : Type*} [Field F] {N₁ m : ℕ}
    (u : Fin N₁ → Fin m → F) (f : Fin N₁ → Fin m)
    (hcols : LinearIndependent F (fun a : Fin N₁ => fun i : Fin N₁ => u i (f a))) :
    LinearIndependent F u := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  let M : Matrix (Fin N₁) (Fin N₁) F := Matrix.of fun a i => u i (f a)
  have hspan : Submodule.span F (Set.range fun a : Fin N₁ => fun i : Fin N₁ => M a i) = ⊤ := by
    rcases Nat.eq_zero_or_pos N₁ with rfl | hn
    · rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · have : Nonempty (Fin N₁) := ⟨⟨0, hn⟩⟩
      have hcard : Fintype.card (Fin N₁) = Module.finrank F (Fin N₁ → F) := by
        rw [Fintype.card_fin, Module.finrank_fin_fun]
      convert (basisOfLinearIndependentOfCardEqFinrank hcols hcard).span_eq
      simp [coe_basisOfLinearIndependentOfCardEqFinrank, M]
  intro i
  have hi : (Pi.single i (1 : F) : Fin N₁ → F) ∈
      Submodule.span F (Set.range fun a : Fin N₁ => fun r : Fin N₁ => M a r) :=
    hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hi
  obtain ⟨c, hc⟩ := hi
  have h1 : α i = ∑ r : Fin N₁, α r * (Pi.single i (1 : F) : Fin N₁ → F) r := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [Pi.single_eq_of_ne hri]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [h1, ← hc]
  calc
    ∑ r : Fin N₁, α r * (∑ a : Fin N₁, c a • fun r' : Fin N₁ => M a r') r
        = ∑ a : Fin N₁, c a * (∑ r : Fin N₁, α r * u r (f a)) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by
            dsimp [M]; ring
    _ = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hfa := congrFun hα (f a)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfa
          rw [hfa, mul_zero]

private lemma finrank_le_card_nonzero_pairing_zmod {p n : ℕ} [Fact p.Prime]
    (b : Fin n → (Fin n → ZMod p)) (hb : LinearIndependent (ZMod p) b)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) V ≤
      (Finset.univ.filter fun i : Fin n => ∃ v ∈ V, ∑ r : Fin n, v r * b i r ≠ 0).card := by
  have h := finrank_le_card_nonzero_pairing b hb V
  refine h.trans (Finset.card_le_card fun i hi => ?_)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi

/-- Key combinatorial bound for Theorem 2 (`Bk` prefix equalities and top inequality) when
    deleting at most `p^{k+1} - 1` elements from `2 p^{k+1} + p^k - 3` direct-sum bases of
    `PGroupModel p lvl` (`Antitone lvl`, `1 ≤ lvl i ≤ k + 1`). -/
lemma bases_deletion_Bk_bounds {p k N₁ m : ℕ} (hp : p.Prime) [Fact p.Prime]
    {lvl : Fin N₁ → ℕ} (hlvl_ge : ∀ i, 1 ≤ lvl i)
    (B : Fin (2 * p ^ (k + 1) + p ^ k - 3) → Fin N₁ → PGroupModel p lvl)
    (hB : ∀ t, IsDirectSumBasis (B t))
    (del : Finset (Fin (2 * p ^ (k + 1) + p ^ k - 3) × Fin N₁))
    (hdel : del.card ≤ p ^ (k + 1) - 1)
    (e : Fin m ≃
      {q : Fin (2 * p ^ (k + 1) + p ^ k - 3) × Fin N₁ //
        q ∈ (Finset.univ : Finset (Fin (2 * p ^ (k + 1) + p ^ k - 3) × Fin N₁)) \ del})
    (N : Fin (k + 1) → ℕ) (hN : Antitone N) (hN0 : N 0 = N₁) :
    let u : Fin (N 0) → Fin m → ZMod p := fun i a =>
      modPReduction hp hlvl_ge (B (e a).1.1 (e a).1.2) ⟨i.1, hN0 ▸ i.2⟩
    LinearIndependent (ZMod p) u ∧
      (∀ r : Fin k,
        let N_r : Fin (r.1 + 1) → ℕ := fun j => N ⟨j.1, by omega⟩
        let hN_r : Antitone N_r := fun _ _ h => hN (Fin.mk_le_mk.mpr h)
        Bk p r.1 (layerSpace hN_r (fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le _))⟩)) =
          2 * D_prefix p r.1 N_r) ∧
      2 * D_prefix p k N - (p ^ (k + 1) : ℤ) < Bk p k (layerSpace hN u) := by
  let b := 2 * p ^ (k + 1) + p ^ k - 3
  let u : Fin (N 0) → Fin m → ZMod p := fun i a =>
    modPReduction hp hlvl_ge (B (e a).1.1 (e a).1.2) ⟨i.1, hN0 ▸ i.2⟩
  have hpow1_ge : 2 ≤ p ^ (k + 1) := by
    have : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    have h2pow : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left 2 (by positivity)
    omega
  have hpow0_ge : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hb_ge : 3 ≤ 2 * p ^ (k + 1) + p ^ k := by omega
  have hdel_lt_b : del.card < b := by omega
  have hex_intact : ∃ t0 : Fin b, ∀ i : Fin N₁, (t0, i) ∉ del := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin b)) ⊆ del.image Prod.fst := by
      intro t _
      obtain ⟨i, hi⟩ := hall t
      exact Finset.mem_image.mpr ⟨(t, i), hi, rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨t0, ht0⟩ := hex_intact
  let eN : Fin (N 0) ≃ Fin N₁ := finCongr hN0
  let f : Fin (N 0) → Fin m := fun a =>
    e.symm ⟨(t0, eN a), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht0 _⟩⟩
  have huf : ∀ x : Fin (N 0), ∀ r : Fin N₁,
      u (eN.symm r) (f x) = modPReduction hp hlvl_ge (B t0 (eN x)) r := by
    intro x r
    have hf : (e (f x)).1 = (t0, eN x) := congrArg Subtype.val (e.apply_symm_apply _)
    have hr : (⟨(eN.symm r).1, hN0 ▸ (eN.symm r).2⟩ : Fin N₁) = r := by
      ext; simp [eN]
    simp only [u, hf, hr]
  have hcols_li : LinearIndependent (ZMod p) (fun a : Fin (N 0) => fun i : Fin (N 0) => u i (f a)) := by
    have hli0 := directSumBasis_modP_li hp hlvl_ge (hB t0)
    rw [Fintype.linearIndependent_iff] at hli0 ⊢
    intro c hc i
    have hc' : ∑ a : Fin N₁, c (eN.symm a) • modPReduction hp hlvl_ge (B t0 a) = 0 := by
      ext r
      have hr := congrFun hc (eN.symm r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      rw [← hr]
      symm
      refine Fintype.sum_equiv eN _ _ fun x => ?_
      rw [eN.symm_apply_apply x, huf x r]
    have := hli0 (fun a => c (eN.symm a)) hc' (eN i)
    simpa [eN] using this
  have hli : LinearIndependent (ZMod p) u := row_linIndep_of_submatrix_col_linIndep u f hcols_li
  have hS_lb : ∀ S : Finset (Fin m),
      b * supportDim (layerSpace hN u 0) S ≤ S.card + del.card := by
    intro S
    let U0 := layerSpace hN u 0
    let W := supportedOn U0 S
    let ψ : (Fin N₁ → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
      { toFun := fun v a => ∑ i : Fin N₁, v i * u ⟨i.1, hN0.symm ▸ i.2⟩ a
        map_add' := fun v₁ v₂ => by ext a; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by ext a; simp [mul_assoc, Finset.mul_sum] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hlin : ∑ j : Fin (N 0), v ⟨j.1, hN0 ▸ j.2⟩ • u j = 0 := by
        ext a
        have ha := congrFun hv a
        simp only [Pi.zero_apply] at ha
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← ha]
        symm
        exact Fintype.sum_equiv (finCongr hN0).symm _ _ fun _ => rfl
      have hzero := Fintype.linearIndependent_iff.mp hli (fun j => v ⟨j.1, hN0 ▸ j.2⟩) hlin
      ext i
      exact hzero ⟨i.1, hN0.symm ▸ i.2⟩
    have hW_le_range : W ≤ LinearMap.range ψ := by
      intro w hw
      have hwU : w ∈ U0 := hw.1
      change w ∈ Submodule.span (ZMod p) (Set.range (layerPrefix hN u 0)) at hwU
      rw [Submodule.mem_span_range_iff_exists_fun] at hwU
      obtain ⟨c, rfl⟩ := hwU
      refine ⟨fun i => c ⟨i.1, hN0.symm ▸ i.2⟩, ?_⟩
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, layerPrefix]
      exact Fintype.sum_equiv (finCongr hN0).symm _ _ fun _ => rfl
    let V : Submodule (ZMod p) (Fin N₁ → ZMod p) := W.comap ψ
    have hV_dim : Module.finrank (ZMod p) V = supportDim U0 S := by
      let iso : V ≃ₗ[ZMod p] W :=
        { toFun := fun v => ⟨ψ v.1, v.2⟩
          invFun := fun w => by
            have hwR := hW_le_range w.2
            exact ⟨Classical.choose hwR, by
              rw [Submodule.mem_comap, Classical.choose_spec hwR]
              exact w.2⟩
          left_inv := fun v => Subtype.ext (hψ_inj (Classical.choose_spec (hW_le_range v.2)))
          right_inv := fun w => Subtype.ext (Classical.choose_spec (hW_le_range w.2))
          map_add' := fun v₁ v₂ => Subtype.ext (ψ.map_add v₁.1 v₂.1)
          map_smul' := fun r v => Subtype.ext (ψ.map_smul r v.1) }
      rw [iso.finrank_eq]
      rfl
    let Sall : Finset (Fin b × Fin N₁) :=
      Finset.univ.filter fun q => ∃ v ∈ V,
        ∑ i : Fin N₁, v i * modPReduction hp hlvl_ge (B q.1 q.2) i ≠ 0
    have hle_t : ∀ t : Fin b,
        supportDim U0 S ≤
          (Finset.univ.filter fun i : Fin N₁ =>
            ∃ v ∈ V, ∑ r : Fin N₁, v r * modPReduction hp hlvl_ge (B t i) r ≠ 0).card := by
      intro t
      rw [← hV_dim]
      exact finrank_le_card_nonzero_pairing_zmod
        (fun i => modPReduction hp hlvl_ge (B t i))
        (directSumBasis_modP_li hp hlvl_ge (hB t)) V
    have hsum_card : b * supportDim U0 S ≤ Sall.card := by
      calc
        b * supportDim U0 S = ∑ _ : Fin b, supportDim U0 S := by simp
        _ ≤ ∑ t : Fin b,
              (Finset.univ.filter fun i : Fin N₁ =>
                ∃ v ∈ V, ∑ r : Fin N₁, v r * modPReduction hp hlvl_ge (B t i) r ≠ 0).card :=
            Finset.sum_le_sum fun t _ => hle_t t
        _ = Sall.card := by
            symm
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
            · intro q hq
              rw [Finset.mem_sigma]
              exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩
            · intro q₁ _ q₂ _ heq
              cases q₁; cases q₂; simpa using heq
            · intro x hx
              rw [Finset.mem_sigma] at hx
              exact ⟨(x.1, x.2), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx.2).2⟩, rfl⟩
    have hsdiff : Sall.card ≤ (Sall \ del).card + del.card := by
      have hsub : Sall ⊆ (Sall \ del) ∪ del := fun q hq =>
        if hqd : q ∈ del then Finset.mem_union_right _ hqd
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hqd⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsdiff_le_S : (Sall \ del).card ≤ S.card := by
      let Sfin : Finset (Fin m) := Finset.univ.filter fun a : Fin m =>
        ∃ v ∈ V, ψ v a ≠ 0
      have hbij : (Sall \ del).card = Sfin.card := by
        refine Finset.card_bij (fun q hq =>
            e.symm ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hq).2⟩⟩)
          ?_ ?_ ?_
        · intro q hq
          have hqS := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hqS with ⟨v, hvV, hvnz⟩
          refine ⟨v, hvV, ?_⟩
          simpa [ψ, u] using hvnz
        · intro q₁ hq₁ q₂ hq₂ heq
          have h' := congrArg (fun a => (e a).1) heq
          simpa using h'
        · intro a ha
          have haS := (Finset.mem_filter.mp ha).2
          refine ⟨(e a).1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (Finset.mem_sdiff.mp (e a).2).2⟩, by simp⟩
          rcases haS with ⟨v, hvV, hvnz⟩
          exact ⟨v, hvV, by simpa [ψ, u] using hvnz⟩
      have hsub_S : Sfin ⊆ S := by
        intro a ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨v, hvV, hvnz⟩
        by_contra haS
        exact hvnz ((hvV : ψ v ∈ W).2 a haS)
      exact hbij ▸ Finset.card_le_card hsub_S
    change b * supportDim U0 S ≤ S.card + del.card
    omega
  refine ⟨hli, ?_, ?_⟩
  · intro r
    let N_r : Fin (r.1 + 1) → ℕ := fun j => N ⟨j.1, by omega⟩
    let hN_r : Antitone N_r := fun _ _ h => hN (Fin.mk_le_mk.mpr h)
    let u_r : Fin (N_r 0) → Fin m → ZMod p :=
      fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le _))⟩
    have hli_r : LinearIndependent (ZMod p) u_r := hli
    have hupper : Bk p r.1 (layerSpace hN_r u_r) ≤ 2 * D_prefix p r.1 N_r := by
      have hle := Bk_le_two_mul_D p r.1 (layerSpace hN_r u_r)
      have hdim : ∀ j : Fin (r.1 + 1), Module.finrank (ZMod p) (layerSpace hN_r u_r j) = N_r j :=
        fun j => layerSpace_finrank hN_r hli_r j
      simp_rw [hdim, ← two_mul_D_prefix] at hle
      exact hle
    have hlower : 2 * D_prefix p r.1 N_r ≤ Bk p r.1 (layerSpace hN_r u_r) := by
      obtain ⟨S, hS⟩ := exists_subset_Bk_eq p r.1 (layerSpace hN_r u_r)
      rw [hS]
      have hdim : ∀ j : Fin (r.1 + 1), Module.finrank (ZMod p) (layerSpace hN_r u_r j) = N_r j :=
        fun j => layerSpace_finrank hN_r hli_r j
      simp_rw [hdim]
      rw [← two_mul_D_prefix]
      have hBk_nn : 0 ≤ BkTerm p r.1 (layerSpace hN_r u_r) S := by
        unfold BkTerm
        let d0 : ℕ := supportDim (layerSpace hN u 0) S
        have hd_le : ∀ j : Fin (r.1 + 1), supportDim (layerSpace hN_r u_r j) S ≤ d0 := by
          intro j
          have hsub_space : layerSpace hN_r u_r j ≤ layerSpace hN u 0 := by
            have heq : layerSpace hN_r u_r j = layerSpace hN u ⟨j.1, by omega⟩ := by
              ext w; rfl
            rw [heq]
            exact layerSpace_antitone hN u (Fin.zero_le _)
          exact Submodule.finrank_mono (fun w hw => ⟨hsub_space hw.1, hw.2⟩)
        have hcoeff_nn : ∀ j : Fin (r.1 + 1), 0 ≤ A_coeff p (j : ℕ) + E_coeff p (j : ℕ) :=
          fun j => add_nonneg (A_coeff_nonneg hp.one_le _) (E_coeff_nonneg hp.one_le _)
        have hsum_le :
            ∑ j : Fin (r.1 + 1),
                (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (supportDim (layerSpace hN_r u_r j) S : ℤ) ≤
              (2 * (p ^ (r.1 + 1) : ℤ) + (p ^ r.1 : ℤ) - 3) * (d0 : ℤ) := by
          calc
            ∑ j : Fin (r.1 + 1),
                (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) *
                  (supportDim (layerSpace hN_r u_r j) S : ℤ)
                ≤ ∑ j : Fin (r.1 + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (d0 : ℤ) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le j) (hcoeff_nn j)
            _ = (∑ j : Fin (r.1 + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ))) * (d0 : ℤ) := by
                  rw [← Finset.sum_mul]
            _ = (2 * (p ^ (r.1 + 1) : ℤ) + (p ^ r.1 : ℤ) - 3) * (d0 : ℤ) := by
                  rw [sum_A_coeff_add_E_coeff]
        by_cases hd0 : d0 = 0
        · have h0 : ∑ j : Fin (r.1 + 1),
              (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) *
                (supportDim (layerSpace hN_r u_r j) S : ℤ) ≤ 0 := by
            simpa [hd0] using hsum_le
          have hS_nn : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
          linarith
        · have hd0_ge1 : (1 : ℤ) ≤ (d0 : ℤ) := by omega
          have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by have := r.2; omega)
          have hr1 : r.1 + 1 ≤ k := r.2
          have hr0 : r.1 ≤ k - 1 := by omega
          have hp_r1 : (p ^ (r.1 + 1) : ℤ) ≤ (p ^ k : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right hp.pos hr1
          have hp_r0 : (p ^ r.1 : ℤ) ≤ (p ^ (k - 1) : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right hp.pos hr0
          have hbZ : (b : ℤ) = 2 * (p ^ (k + 1) : ℤ) + (p ^ k : ℤ) - 3 := by
            dsimp [b]; zify [hb_ge]
          have hdiff_pow :
              ((b : ℤ) - (2 * (p ^ (r.1 + 1) : ℤ) + (p ^ r.1 : ℤ) - 3)) ≥
                2 * (p ^ (k + 1) : ℤ) - (p ^ k : ℤ) - (p ^ (k - 1) : ℤ) := by
            linarith
          have hpk1 : (p ^ (k + 1) : ℤ) = (p : ℤ) * (p : ℤ) * (p ^ (k - 1) : ℤ) := by
            have hk_eq : k + 1 = (k - 1) + 2 := by omega
            rw [hk_eq, pow_add, pow_two]; ring
          have hpk0 : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, pow_succ']
          have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
          have hpk_nn : (0 : ℤ) ≤ (p ^ (k - 1) : ℤ) := by positivity
          have hpk_ge1 : (1 : ℤ) ≤ (p ^ (k - 1) : ℤ) := by
            exact_mod_cast Nat.one_le_pow (k - 1) p hp.pos
          have hgap : (p ^ (k + 1) : ℤ) ≤ 2 * (p ^ (k + 1) : ℤ) - (p ^ k : ℤ) - (p ^ (k - 1) : ℤ) := by
            rw [hpk1, hpk0]
            have hp_quad : (1 : ℤ) ≤ ((p : ℤ) * (p : ℤ) - (p : ℤ) - 1) := by nlinarith
            nlinarith
          have hS_lbZ : (b : ℤ) * (d0 : ℤ) - (del.card : ℤ) ≤ (S.card : ℤ) := by
            have h1 : ((b * d0 : ℕ) : ℤ) ≤ ((S.card + del.card : ℕ) : ℤ) := by
              exact_mod_cast hS_lb S
            push_cast at h1; linarith
          have hdelZ : (del.card : ℤ) ≤ (p ^ (k + 1) : ℤ) - 1 := by
            have h1 : (del.card : ℤ) ≤ ((p ^ (k + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hdel
            have hpk1_pos : 1 ≤ p ^ (k + 1) := by omega
            zify [hpk1_pos] at h1; exact h1
          have hgap_nonneg : 0 ≤ (b : ℤ) - (2 * (p ^ (r.1 + 1) : ℤ) + (p ^ r.1 : ℤ) - 3) := by
            have : (0 : ℤ) ≤ (p ^ (k + 1) : ℤ) := by positivity
            linarith
          nlinarith
      linarith
    exact le_antisymm hupper hlower
  · obtain ⟨S, hS⟩ := exists_subset_Bk_eq p k (layerSpace hN u)
    rw [hS]
    have hdim : ∀ j : Fin (k + 1), Module.finrank (ZMod p) (layerSpace hN u j) = N j :=
      fun j => layerSpace_finrank hN hli j
    simp_rw [hdim]
    rw [← two_mul_D_prefix]
    have hBk_gt : - (p ^ (k + 1) : ℤ) < BkTerm p k (layerSpace hN u) S := by
      unfold BkTerm
      let d0 : ℕ := supportDim (layerSpace hN u 0) S
      have hd_le : ∀ j : Fin (k + 1), supportDim (layerSpace hN u j) S ≤ d0 := fun j =>
        Submodule.finrank_mono (fun w hw => ⟨layerSpace_antitone hN u (Fin.zero_le j) hw.1, hw.2⟩)
      have hcoeff_nn : ∀ j : Fin (k + 1), 0 ≤ A_coeff p (j : ℕ) + E_coeff p (j : ℕ) :=
        fun j => add_nonneg (A_coeff_nonneg hp.one_le _) (E_coeff_nonneg hp.one_le _)
      have hbZ : (b : ℤ) = 2 * (p ^ (k + 1) : ℤ) + (p ^ k : ℤ) - 3 := by
        dsimp [b]; zify [hb_ge]
      have hsum_le :
          ∑ j : Fin (k + 1),
              (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (supportDim (layerSpace hN u j) S : ℤ) ≤
            (b : ℤ) * (d0 : ℤ) := by
        calc
          ∑ j : Fin (k + 1),
              (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (supportDim (layerSpace hN u j) S : ℤ)
              ≤ ∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ)) * (d0 : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le j) (hcoeff_nn j)
          _ = (∑ j : Fin (k + 1), (A_coeff p (j : ℕ) + E_coeff p (j : ℕ))) * (d0 : ℤ) := by
                rw [← Finset.sum_mul]
          _ = (b : ℤ) * (d0 : ℤ) := by
                rw [sum_A_coeff_add_E_coeff, hbZ]
      have hS_lbZ : (b : ℤ) * (d0 : ℤ) - (del.card : ℤ) ≤ (S.card : ℤ) := by
        have h1 : ((b * d0 : ℕ) : ℤ) ≤ ((S.card + del.card : ℕ) : ℤ) := by
          exact_mod_cast hS_lb S
        push_cast at h1; linarith
      have hdelZ : (del.card : ℤ) ≤ (p ^ (k + 1) : ℤ) - 1 := by
        have h1 : (del.card : ℤ) ≤ ((p ^ (k + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hdel
        have hpk1_pos : 1 ≤ p ^ (k + 1) := by omega
        zify [hpk1_pos] at h1; exact h1
      linarith
    linarith

end DeletionBounds

/-! ### Section 3: Main Theorems 2 and 1 -/

section MainTheorems

/-- Helper for Theorem 2 assuming `lvl` is already sorted antitone (`lvl : Fin N₁ → ℕ`). -/
private theorem theorem_main_pgroup_antitone {p k' N₁ m : ℕ} (hp : p.Prime)
    {lvl : Fin N₁ → ℕ} (hlvl_anti : Antitone lvl)
    (hlvl_ge : ∀ i, 1 ≤ lvl i) (hlvl_le : ∀ i, lvl i ≤ k' + 1)
    (B : Fin (2 * p ^ (k' + 1) + p ^ k' - 3) → Fin N₁ → PGroupModel p lvl)
    (hB : ∀ t, IsDirectSumBasis (B t))
    (del : Finset (Fin (2 * p ^ (k' + 1) + p ^ k' - 3) × Fin N₁))
    (hdel : del.card ≤ p ^ (k' + 1) - 1)
    (e : Fin m ≃
      {q : Fin (2 * p ^ (k' + 1) + p ^ k' - 3) × Fin N₁ //
        q ∈ (Finset.univ : Finset (Fin (2 * p ^ (k' + 1) + p ^ k' - 3) × Fin N₁)) \ del}) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ∃ J : Finset (Fin m), J.card = groupNilpDeg p lvl ∧
      ∀ (w : Fin m → PGroupModel p lvl) (lam : Fin m → ℤ),
        (∀ a ∈ J, ¬ ((p : ℤ) ∣ lam a)) →
        (∃ c : ZMod p, c ≠ 0 ∧
          ∏ a ∈ J, (AddMonoidAlgebra.single (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a)
            (1 : ZMod p) - 1) = c • sigmaG (PGroupModel p lvl) p) ∧
        (∀ y : PGroupModel p lvl,
          ∃ I ⊆ J, ∑ a ∈ I, (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a) = y) := by
  intro _
  have : Fact p.Prime := ⟨hp⟩
  let N : Fin (k' + 1) → ℕ := fun j => (Finset.univ.filter fun i : Fin N₁ => (j : ℕ) < lvl i).card
  have hN : Antitone N := fun j₁ j₂ h =>
    Finset.card_le_card fun i hi => by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, lt_of_le_of_lt (show (j₁ : ℕ) ≤ (j₂ : ℕ) from h) hi.2⟩
  have hN0 : N 0 = N₁ := by
    have hfilt : (Finset.univ.filter fun i : Fin N₁ => (0 : ℕ) < lvl i) = Finset.univ := by
      ext i; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlvl_ge i⟩⟩
    rw [show N 0 = (Finset.univ.filter fun i : Fin N₁ => (0 : ℕ) < lvl i).card from rfl, hfilt,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨hli, hpref, hBk⟩ :=
    bases_deletion_Bk_bounds hp hlvl_ge B hB del hdel e N hN hN0
  let u : Fin (N 0) → Fin m → ZMod p := fun i a =>
    modPReduction hp hlvl_ge (B (e a).1.1 (e a).1.2) ⟨i.1, hN0 ▸ i.2⟩
  let lvlN : Fin (N 0) → ℕ := fun i => lvl ⟨i.1, hN0 ▸ i.2⟩
  have hlvlN_le : ∀ i : Fin (N 0), lvlN i ≤ k' + 1 := fun i => hlvl_le _
  have hcut : ∀ (j : Fin (k' + 1)) (i : Fin (N 0)), (i : ℕ) < N j ↔ (j : ℕ) < lvlN i := by
    intro j i
    exact antitone_cutoff_iff hlvl_anti (j : ℕ) ⟨i.1, hN0 ▸ i.2⟩
  have hprod_N : (∏ i : Fin (N 0), divPow (u i) (p ^ lvlN i - 1)) ≠ 0 :=
    tower_prod_divPow_ne_zero hp hN u hli lvlN hlvlN_le hcut hpref hBk
  let v : Fin m → PGroupModel p lvl := fun a => B (e a).1.1 (e a).1.2
  have hprod_N1 : (∏ i : Fin N₁, divPow (fun a => modPReduction hp hlvl_ge (v a) i) (p ^ lvl i - 1)) ≠ 0 := by
    convert hprod_N using 1
    exact (Fintype.prod_equiv (finCongr hN0) _ _ fun _ => rfl).symm
  exact additive_basis_of_divPow_prod_ne_zero hp hlvl_ge v hprod_N1

/-- **Theorem 2** (p. 2 of `Additive_Bases_Complete.pdf`, model form):
    For any prime `p`, `k ≥ 1`, and finite abelian `p`-group `G = PGroupModel p lvl` with
    `1 ≤ lvl i ≤ k` (`q = p^k`, `N_G = groupNilpDeg p lvl`), deleting at most `q - 1` occurrences
    from the multiset union of any `2q + q/p - 3` direct-sum bases of `G` leaves a multiset
    containing a subset `J` of size `N_G` that gives a nonzero group-ring certificate `c • Σ_G`
    and an additive basis of `G` for every perturbation `v'_a = λ_a v_a + p w_a` (`p ∤ λ_a`). -/
theorem theorem_main_pgroup {p k N₁ m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {lvl : Fin N₁ → ℕ} (hlvl_ge : ∀ i, 1 ≤ lvl i) (hlvl_le : ∀ i, lvl i ≤ k)
    (B : Fin (2 * p ^ k + p ^ (k - 1) - 3) → Fin N₁ → PGroupModel p lvl)
    (hB : ∀ t, IsDirectSumBasis (B t))
    (del : Finset (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin N₁))
    (hdel : del.card ≤ p ^ k - 1)
    (e : Fin m ≃
      {q : Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin N₁ //
        q ∈ (Finset.univ : Finset (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin N₁)) \ del}) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ∃ J : Finset (Fin m), J.card = groupNilpDeg p lvl ∧
      ∀ (w : Fin m → PGroupModel p lvl) (lam : Fin m → ℤ),
        (∀ a ∈ J, ¬ ((p : ℤ) ∣ lam a)) →
        (∃ c : ZMod p, c ≠ 0 ∧
          ∏ a ∈ J, (AddMonoidAlgebra.single (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a)
            (1 : ZMod p) - 1) = c • sigmaG (PGroupModel p lvl) p) ∧
        (∀ y : PGroupModel p lvl,
          ∃ I ⊆ J, ∑ a ∈ I, (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a) = y) := by
  intro _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm lvl
  let φ : PGroupModel p (lvl ∘ σ) ≃+ PGroupModel p lvl := pgroupModelCongr p lvl σ
  let B' : Fin (2 * p ^ (k' + 1) + p ^ k' - 3) → Fin N₁ → PGroupModel p (lvl ∘ σ) :=
    fun t i => φ.symm (B t i)
  have hB' : ∀ t, IsDirectSumBasis (B' t) := fun t => isDirectSumBasis_map φ.symm (hB t)
  obtain ⟨J, hJcard, hJ⟩ := theorem_main_pgroup_antitone hp hσ_anti
    (fun i => hlvl_ge (σ i)) (fun i => hlvl_le (σ i)) B' hB' del hdel e
  refine ⟨J, ?_, fun w lam hlam => ?_⟩
  · rw [hJcard]
    exact Fintype.sum_equiv σ _ _ fun _ => rfl
  · obtain ⟨⟨c, hc_nz, hprod⟩, hbas⟩ := hJ (fun a => φ.symm (w a)) lam hlam
    obtain ⟨hprod', hbas'⟩ := additive_basis_cert_of_equiv φ hprod hbas
    have hv_eq : ∀ a : Fin m,
        φ (lam a • B' (e a).1.1 (e a).1.2 + (p : ℤ) • φ.symm (w a)) =
          lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a := fun a => by
      rw [map_add, map_zsmul, map_zsmul]
      simp [B']
    simp_rw [hv_eq] at hprod' hbas'
    exact ⟨⟨c, hc_nz, hprod'⟩, hbas'⟩

/-- **Theorem 2 (abstract finite abelian `p`-group form via `G ≃+ PGroupModel p lvl`)**. -/
theorem theorem_main_pgroup_equiv {G : Type*} [Fintype G] [AddCommGroup G]
    {p k N₁ m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {lvl : Fin N₁ → ℕ} (hlvl_ge : ∀ i, 1 ≤ lvl i) (hlvl_le : ∀ i, lvl i ≤ k)
    (φ : G ≃+ PGroupModel p lvl)
    (B : Fin (2 * p ^ k + p ^ (k - 1) - 3) → Fin N₁ → G)
    (hB : ∀ t, IsDirectSumBasis (B t))
    (del : Finset (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin N₁))
    (hdel : del.card ≤ p ^ k - 1)
    (e : Fin m ≃
      {q : Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin N₁ //
        q ∈ (Finset.univ : Finset (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin N₁)) \ del}) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ∃ J : Finset (Fin m), J.card = groupNilpDeg p lvl ∧
      ∀ (w : Fin m → G) (lam : Fin m → ℤ),
        (∀ a ∈ J, ¬ ((p : ℤ) ∣ lam a)) →
        (∃ c : ZMod p, c ≠ 0 ∧
          ∏ a ∈ J, (AddMonoidAlgebra.single (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a)
            (1 : ZMod p) - 1) = c • sigmaG G p) ∧
        (∀ y : G, ∃ I ⊆ J, ∑ a ∈ I, (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a) = y) := by
  intro _
  let B' : Fin (2 * p ^ k + p ^ (k - 1) - 3) → Fin N₁ → PGroupModel p lvl :=
    fun t i => φ (B t i)
  have hB' : ∀ t, IsDirectSumBasis (B' t) := fun t => isDirectSumBasis_map φ (hB t)
  obtain ⟨J, hJcard, hJ⟩ := theorem_main_pgroup hp hk hlvl_ge hlvl_le B' hB' del hdel e
  refine ⟨J, hJcard, fun w lam hlam => ?_⟩
  obtain ⟨⟨c, hc_nz, hprod⟩, hbas⟩ := hJ (fun a => φ (w a)) lam hlam
  obtain ⟨hprod', hbas'⟩ := additive_basis_cert_of_equiv φ.symm hprod hbas
  have hv_eq : ∀ a : Fin m,
      φ.symm (lam a • B' (e a).1.1 (e a).1.2 + (p : ℤ) • φ (w a)) =
        lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a := fun a => by
    rw [map_add, map_zsmul, map_zsmul]
    simp [B']
  simp_rw [hv_eq] at hprod' hbas'
  exact ⟨⟨c, hc_nz, hprod'⟩, hbas'⟩

/-- **Theorem 1** (p. 1 of `Additive_Bases_Complete.pdf`):
    Unified prime-field theorem derived directly as the `k = 1` case of Theorem 2 (`theorem_main_pgroup`),
    uniformly for all primes `p` (including `p = 2`) and all dimensions `n`. -/
theorem theorem_prime_field {p n m : ℕ} (hp : p.Prime)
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
  have hnum : 2 * p ^ 1 + p ^ (1 - 1) - 3 = 2 * p - 2 := by
    simp only [pow_one, Nat.sub_self, pow_zero]; omega
  let lvl : Fin n → ℕ := fun _ => 1
  let φ : (Fin n → ZMod p) ≃+ PGroupModel p lvl :=
    AddEquiv.piCongrRight fun _ => ZMod.ringEquivCongr (pow_one p).symm |>.toAddEquiv
  have hB' : ∀ t : Fin (2 * p ^ 1 + p ^ (1 - 1) - 3), IsDirectSumBasis (B (finCongr hnum t)) := by
    intro t
    have hcard : Fintype.card (Fin n) = Module.finrank (ZMod p) (Fin n → ZMod p) := by
      rw [Fintype.card_fin, Module.finrank_fin_fun]
    let bas : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) :=
      Module.Basis.mk (hB (finCongr hnum t)) (by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
        · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          have hsp := (basisOfLinearIndependentOfCardEqFinrank (hB (finCongr hnum t)) hcard).span_eq
          rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
          exact hsp.ge)
    have hbas_coe : (bas : Fin n → (Fin n → ZMod p)) = B (finCongr hnum t) := by
      ext i j; simp [bas]
    rw [← hbas_coe]
    have hgt : ∀ _ : Fin n, 1 < p := fun _ => hp.one_lt
    exact ⟨fun _ => p, hgt, bas.equivFun.symm.toAddEquiv, fun a => by
      change bas.equivFun.symm (Pi.single a 1) = bas a; simp⟩
  let e_num : Fin (2 * p ^ 1 + p ^ (1 - 1) - 3) × Fin n ≃ Fin (2 * p - 2) × Fin n :=
    Equiv.prodCongr (finCongr hnum) (Equiv.refl _)
  let del' := del.map e_num.symm.toEmbedding
  have hdel' : del'.card ≤ p ^ 1 - 1 := by
    rw [Finset.card_map]; simpa using hdel
  let e' : Fin m ≃
      {q : Fin (2 * p ^ 1 + p ^ (1 - 1) - 3) × Fin n //
        q ∈ (Finset.univ : Finset (Fin (2 * p ^ 1 + p ^ (1 - 1) - 3) × Fin n)) \ del'} :=
    e.trans
      { toFun := fun ⟨q, hq⟩ => ⟨e_num.symm q, by
          rw [Finset.mem_sdiff] at hq ⊢
          refine ⟨Finset.mem_univ _, fun hmem => hq.2 ?_⟩
          rcases Finset.mem_map.mp hmem with ⟨q', hq', heq⟩
          have : q' = q := e_num.symm.injective heq
          exact this ▸ hq'⟩
        invFun := fun ⟨q, hq⟩ => ⟨e_num q, by
          rw [Finset.mem_sdiff] at hq ⊢
          exact ⟨Finset.mem_univ _, fun hmem => hq.2 (Finset.mem_map.mpr
            ⟨e_num q, hmem, e_num.symm_apply_apply q⟩)⟩⟩
        left_inv := fun ⟨q, _⟩ => Subtype.ext (e_num.apply_symm_apply q)
        right_inv := fun ⟨q, _⟩ => Subtype.ext (e_num.symm_apply_apply q) }
  obtain ⟨J, hJcard, hJ⟩ := theorem_main_pgroup_equiv hp le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
    φ (fun t => B (finCongr hnum t)) hB' del' hdel' e'
  refine ⟨J, ?_, fun c hc y => ?_⟩
  · simpa [groupNilpDeg, lvl] using hJcard
  · let lam : Fin m → ℤ := fun j => if j ∈ J then ((c j).val : ℤ) else 1
    have hlam : ∀ j ∈ J, ¬ ((p : ℤ) ∣ lam j) := by
      intro j hj hdvd
      have hc0 : c j = 0 := by
        have hpos : (c j).val < p := ZMod.val_lt (c j)
        have hnn : 0 ≤ ((c j).val : ℤ) := Nat.cast_nonneg _
        have hlam_eq : lam j = ((c j).val : ℤ) := ite_eq_left hj
        rw [hlam_eq] at hdvd
        rcases hdvd with ⟨t, ht⟩
        have ht0 : t = 0 := by nlinarith
        rw [ht0, mul_zero] at ht
        have hv0 : (c j).val = 0 := by omega
        rw [← ZMod.natCast_zmod_val (c j), hv0, Nat.cast_zero]
      exact hc j hj hc0
    obtain ⟨_, hbas⟩ := hJ (fun _ => 0) lam hlam
    obtain ⟨I, hIJ, hIy⟩ := hbas y
    refine ⟨I, hIJ, ?_⟩
    rw [← hIy]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjJ : j ∈ J := hIJ hj
    have he1 : (e' j).1.1 = (finCongr hnum).symm (e j).1.1 := rfl
    have he2 : (e' j).1.2 = (e j).1.2 := rfl
    simp only [smul_zero, add_zero, he1, he2, Equiv.apply_symm_apply]
    ext idx
    simp [lam, hjJ, zsmul_eq_mul]

end MainTheorems

/-! ### Section 4: Corollary 3 (Prime-power bounds & lower bound) -/

section Corollary3

/-- **Corollary 3 (upper bound)**: For any prime power `q = p^k` (`k ≥ 1`) and any `n ≥ 1`,
    any `2 p^k + p^{k-1} - 3` `Module.Basis` of `(ZMod (p^k))^n` have an additive basis
    in their multiset union without deletions. The deletion-robust statement is
    `theorem_main_pgroup` above. -/
theorem corollary_all_prime_powers {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (B : Fin (2 * p ^ k + p ^ (k - 1) - 3) →
      Module.Basis (Fin n) (ZMod (p ^ k)) (Fin n → ZMod (p ^ k))) :
    ∀ y : Fin n → ZMod (p ^ k),
      ∃ I : Finset (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin n),
        ∑ q ∈ I, B q.1 q.2 = y := by
  have : Fact p.Prime := ⟨hp⟩
  let lvl : Fin n → ℕ := fun _ => k
  let e : Fin (Fintype.card (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin n)) ≃
      {q : Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin n //
        q ∈ (Finset.univ : Finset (Fin (2 * p ^ k + p ^ (k - 1) - 3) × Fin n)) \ ∅} :=
    (Fintype.equivFin _).symm.trans
      { toFun := fun q => ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, Finset.notMem_empty q⟩⟩
        invFun := fun q => q.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hB : ∀ t, IsDirectSumBasis (fun i => (B t i : PGroupModel p lvl)) :=
    fun t => isDirectSumBasis_of_moduleBasis hp hk (B t)
  obtain ⟨_, _, hJ⟩ := theorem_main_pgroup hp hk (fun _ => hk) (fun _ => le_rfl)
    (fun t i => B t i) hB ∅ (by simp) e
  obtain ⟨_, hbas⟩ := hJ (fun _ => 0) (fun _ => 1) (fun _ _ hdvd => by
    have := Int.le_of_dvd one_pos hdvd
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    omega)
  intro y
  obtain ⟨I, _, hIy⟩ := hbas y
  refine ⟨I.image (fun a => (e a).1), ?_⟩
  have hinj : Function.Injective (fun a => (e a).1) := fun a₁ a₂ h => e.injective (Subtype.ext h)
  rw [Finset.sum_image (fun a _ b _ h => hinj h), ← hIy]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- **Corollary 3 (`c(2) = 1`)**: A single linear basis of `(ZMod 2)^n` is already an additive
    basis of `(ZMod 2)^n`. -/
theorem single_basis_zmod2 {n : ℕ} (b : Fin n → (Fin n → ZMod 2))
    (hb : LinearIndependent (ZMod 2) b) :
    ∀ y : Fin n → ZMod 2, ∃ I : Finset (Fin n), ∑ i ∈ I, b i = y := by
  have hspan : Submodule.span (ZMod 2) (Set.range b) = ⊤ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hcard : Fintype.card (Fin n) = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
        rw [Fintype.card_fin, Module.finrank_fin_fun]
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hb hcard).span_eq
  intro y
  have hy : y ∈ Submodule.span (ZMod 2) (Set.range b) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨α, hα⟩ := hy
  refine ⟨Finset.univ.filter fun i : Fin n => α i ≠ 0, ?_⟩
  rw [Finset.sum_filter, ← hα]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ x : ZMod 2, (if x ≠ 0 then b i else 0) = x • b i := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · have hx1 : x = 1 := by
        have hv := ZMod.val_lt x
        have hv0 : x.val ≠ 0 := fun h => hx (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
        have hv1 : x.val = 1 := by omega
        rw [← ZMod.natCast_zmod_val x, hv1]; rfl
      rw [ite_eq_left hx, hx1, one_smul]
  exact hterm (α i)

private def vec2 {m : ℕ} (a b : ZMod m) : Fin 2 → ZMod m :=
  ![a, b]

private def pairBasis {m : ℕ} (v₀ v₁ inv₀ inv₁ : Fin 2 → ZMod m)
    (heq : ∀ (x₀ x₁ : ZMod m),
      (x₀ • v₀ + x₁ • v₁) 0 * inv₀ 0 + (x₀ • v₀ + x₁ • v₁) 1 * inv₀ 1 = x₀ ∧
      (x₀ • v₀ + x₁ • v₁) 0 * inv₁ 0 + (x₀ • v₀ + x₁ • v₁) 1 * inv₁ 1 = x₁)
    (hrec : ∀ y : Fin 2 → ZMod m,
      (y 0 * inv₀ 0 + y 1 * inv₀ 1) • v₀ + (y 0 * inv₁ 0 + y 1 * inv₁ 1) • v₁ = y) :
    Module.Basis (Fin 2) (ZMod m) (Fin 2 → ZMod m) :=
  Module.Basis.ofEquivFun
    { toFun := fun y => ![y 0 * inv₀ 0 + y 1 * inv₀ 1, y 0 * inv₁ 0 + y 1 * inv₁ 1]
      invFun := fun c => c 0 • v₀ + c 1 • v₁
      left_inv := fun y => by simpa using hrec y
      right_inv := fun c => by
        ext j
        fin_cases j
        · simpa using (heq (c 0) (c 1)).1
        · simpa using (heq (c 0) (c 1)).2
      map_add' := fun y₁ y₂ => by
        ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r y => by
        ext j; fin_cases j <;> simp <;> ring }

/-- **Corollary 3 (lower bound `c(m) ≥ m` for every integer `m ≥ 3`)**:
    There exist `m - 1` free-module bases of `(ZMod m)^2` whose multiset union misses `(m - 1, 0)`. -/
theorem prop_lower_bound {m : ℕ} (hm : 3 ≤ m) :
    ∃ (B : Fin (m - 1) → Module.Basis (Fin 2) (ZMod m) (Fin 2 → ZMod m))
      (target : Fin 2 → ZMod m),
      ∀ I : Finset (Fin (m - 1) × Fin 2), ∑ q ∈ I, B q.1 q.2 ≠ target := by
  let b_std : Module.Basis (Fin 2) (ZMod m) (Fin 2 → ZMod m) :=
    pairBasis (vec2 1 0) (vec2 0 1) (vec2 1 0) (vec2 0 1)
      (fun x₀ x₁ => by simp [vec2])
      (fun y => by ext j; fin_cases j <;> simp [vec2])
  let b_shear1 : Module.Basis (Fin 2) (ZMod m) (Fin 2 → ZMod m) :=
    pairBasis (vec2 1 0) (vec2 1 1) (vec2 1 (-1)) (vec2 0 1)
      (fun x₀ x₁ => by constructor <;> simp [vec2])
      (fun y => by ext j; fin_cases j <;> simp [vec2])
  let b_shear2 : Module.Basis (Fin 2) (ZMod m) (Fin 2 → ZMod m) :=
    pairBasis (vec2 0 1) (vec2 (-1) 1) (vec2 1 1) (vec2 (-1) 0)
      (fun x₀ x₁ => by constructor <;> simp [vec2])
      (fun y => by ext j; fin_cases j <;> simp [vec2])
  let B : Fin (m - 1) → Module.Basis (Fin 2) (ZMod m) (Fin 2 → ZMod m) := fun t =>
    if (t : ℕ) < m - 3 then b_std
    else if (t : ℕ) = m - 3 then b_shear1
    else b_shear2
  have hb_std0 : b_std 0 = vec2 1 0 := by ext j; fin_cases j <;> simp [b_std, pairBasis, vec2]
  have hb_std1 : b_std 1 = vec2 0 1 := by ext j; fin_cases j <;> simp [b_std, pairBasis, vec2]
  have hb_sh1_0 : b_shear1 0 = vec2 1 0 := by
    ext j; fin_cases j <;> simp [b_shear1, pairBasis, vec2]
  have hb_sh1_1 : b_shear1 1 = vec2 1 1 := by
    ext j; fin_cases j <;> simp [b_shear1, pairBasis, vec2]
  have hb_sh2_0 : b_shear2 0 = vec2 0 1 := by
    ext j; fin_cases j <;> simp [b_shear2, pairBasis, vec2]
  have hb_sh2_1 : b_shear2 1 = vec2 (-1) 1 := by
    ext j; fin_cases j <;> simp [b_shear2, pairBasis, vec2]
  refine ⟨B, vec2 ((m - 1 : ℕ) : ZMod m) 0, fun I hsum => ?_⟩
  let t3 : Fin (m - 1) := ⟨m - 3, by omega⟩
  let t2 : Fin (m - 1) := ⟨m - 2, by omega⟩
  let c1 : ℕ :=
    (Finset.univ.filter fun t : Fin (m - 3) => (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I).card +
      (if (t3, (0 : Fin 2)) ∈ I then 1 else 0)
  let c2 : ℕ :=
    (Finset.univ.filter fun t : Fin (m - 3) => (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I).card +
      (if (t2, (0 : Fin 2)) ∈ I then 1 else 0)
  let a : ℕ := if (t3, (1 : Fin 2)) ∈ I then 1 else 0
  let e : ℕ := if (t2, (1 : Fin 2)) ∈ I then 1 else 0
  have hc1_le : c1 ≤ m - 2 := by
    have hcard : (Finset.univ.filter fun t : Fin (m - 3) => (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I).card ≤ m - 3 :=
      (Finset.card_le_univ _).trans (by simp)
    dsimp [c1]; split_ifs <;> omega
  have hc2_le : c2 ≤ m - 2 := by
    have hcard : (Finset.univ.filter fun t : Fin (m - 3) => (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I).card ≤ m - 3 :=
      (Finset.card_le_univ _).trans (by simp)
    dsimp [c2]; split_ifs <;> omega
  have ha_le : a ≤ 1 := by dsimp [a]; split_ifs <;> omega
  have he_le : e ≤ 1 := by dsimp [e]; split_ifs <;> omega
  have hB_eval0 : ∀ t : Fin (m - 1), ∀ j : Fin 2, (B t j) 0 =
      if (t : ℕ) < m - 3 then (if j = 0 then 1 else 0)
      else if (t : ℕ) = m - 3 then 1
      else (if j = 0 then 0 else -1) := by
    intro t j
    dsimp [B]
    have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    by_cases h1 : (t : ℕ) < m - 3
    · rcases hj01 with rfl | rfl <;> simp [h1, hb_std0, hb_std1, vec2]
    · by_cases h2 : (t : ℕ) = m - 3
      · rcases hj01 with rfl | rfl <;> simp [h2, hb_sh1_0, hb_sh1_1, vec2]
      · rcases hj01 with rfl | rfl <;> simp [h1, h2, hb_sh2_0, hb_sh2_1, vec2]
  have hB_eval1 : ∀ t : Fin (m - 1), ∀ j : Fin 2, (B t j) 1 =
      if (t : ℕ) ≤ m - 3 then (if j = 0 then 0 else 1)
      else 1 := by
    intro t j
    dsimp [B]
    have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    by_cases h1 : (t : ℕ) < m - 3
    · have hle : (t : ℕ) ≤ m - 3 := by omega
      rcases hj01 with rfl | rfl <;> simp [h1, hle, hb_std0, hb_std1, vec2]
    · by_cases h2 : (t : ℕ) = m - 3
      · rcases hj01 with rfl | rfl <;> simp [h2, hb_sh1_0, hb_sh1_1, vec2]
      · have hnle : ¬ (t : ℕ) ≤ m - 3 := by omega
        rcases hj01 with rfl | rfl <;> simp [h1, h2, hnle, hb_sh2_0, hb_sh2_1, vec2]
  have hsplit_sum : ∀ f : Fin (m - 1) × Fin 2 → ZMod m,
      (∑ q ∈ I, f q) =
        (∑ t : Fin (m - 3), if (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I then f (⟨t.1, by omega⟩, 0) else 0) +
        (∑ t : Fin (m - 3), if (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I then f (⟨t.1, by omega⟩, 1) else 0) +
        (if (t3, (0 : Fin 2)) ∈ I then f (t3, 0) else 0) +
        (if (t3, (1 : Fin 2)) ∈ I then f (t3, 1) else 0) +
        (if (t2, (0 : Fin 2)) ∈ I then f (t2, 0) else 0) +
        (if (t2, (1 : Fin 2)) ∈ I then f (t2, 1) else 0) := by
    intro f
    have hIf : (∑ q ∈ I, f q) = ∑ q : Fin (m - 1) × Fin 2, if q ∈ I then f q else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext q; simp
    rw [hIf]
    have huniv :
        (∑ q : Fin (m - 1) × Fin 2, if q ∈ I then f q else 0) =
          ∑ t : Fin (m - 1), ((if (t, (0 : Fin 2)) ∈ I then f (t, 0) else 0) +
            (if (t, (1 : Fin 2)) ∈ I then f (t, 1) else 0)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Fin.sum_univ_two _
    rw [huniv, Finset.sum_add_distrib]
    have hsplit_t : ∀ g : Fin (m - 1) → ZMod m,
        (∑ t : Fin (m - 1), g t) =
          (∑ t : Fin (m - 3), g ⟨t.1, by omega⟩) + g t3 + g t2 := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (m - 1) => (t : ℕ) < m - 3)]
      have hpart1 : (∑ t ∈ Finset.univ.filter (fun t : Fin (m - 1) => (t : ℕ) < m - 3), g t) =
          ∑ t : Fin (m - 3), g ⟨t.1, by omega⟩ := by
        symm
        refine Finset.sum_bij (fun t _ => (⟨t.1, by omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
        · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) h)
        · intro t ht
          have hlt := (Finset.mem_filter.mp ht).2
          exact ⟨⟨t.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      have hpart2 : (∑ t ∈ Finset.univ.filter (fun t : Fin (m - 1) => ¬ (t : ℕ) < m - 3), g t) =
          g t3 + g t2 := by
        have hset : Finset.univ.filter (fun t : Fin (m - 1) => ¬ (t : ℕ) < m - 3) = {t3, t2} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, t3, t2]
          omega
        rw [hset, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [t3, t2] at this; omega)]
      rw [hpart1, hpart2, add_assoc]
    rw [hsplit_t (fun t => if (t, (0 : Fin 2)) ∈ I then f (t, 0) else 0),
      hsplit_t (fun t => if (t, (1 : Fin 2)) ∈ I then f (t, 1) else 0)]
    ring
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  have hsum0 : (∑ q ∈ I, B q.1 q.2) 0 = ((c1 + a : ℕ) : ZMod m) - (e : ZMod m) := by
    rw [Finset.sum_apply, hsplit_sum (fun q => (B q.1 q.2) 0)]
    have hA : (∑ t : Fin (m - 3),
        if (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I then (B ⟨t.1, by omega⟩ 0) 0 else 0) =
        ((Finset.univ.filter fun t : Fin (m - 3) => (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I).card : ZMod m) := by
      have hcon : ∀ t : Fin (m - 3),
          (if (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I then (B ⟨t.1, by omega⟩ 0) 0 else 0) =
            if (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I then 1 else 0 := fun t => by
        rw [hB_eval0]; simp [t.2]
      simp_rw [hcon]; rw [← Finset.sum_filter]; simp
    have hB0 : (∑ t : Fin (m - 3),
        if (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I then (B ⟨t.1, by omega⟩ 1) 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [hB_eval0]; simp [t.2, h10]
    have hC : (if (t3, (0 : Fin 2)) ∈ I then (B t3 0) 0 else 0) =
        if (t3, (0 : Fin 2)) ∈ I then 1 else 0 := by
      rw [hB_eval0]; simp [t3]
    have hD : (if (t3, (1 : Fin 2)) ∈ I then (B t3 1) 0 else 0) =
        if (t3, (1 : Fin 2)) ∈ I then 1 else 0 := by
      rw [hB_eval0]; simp [t3]
    have hE : (if (t2, (0 : Fin 2)) ∈ I then (B t2 0) 0 else 0) = 0 := by
      rw [hB_eval0]; simp [t2, show ¬ (m - 2 < m - 3) by omega, show m - 2 ≠ m - 3 by omega]
    have hF : (if (t2, (1 : Fin 2)) ∈ I then (B t2 1) 0 else 0) =
        if (t2, (1 : Fin 2)) ∈ I then (-1 : ZMod m) else 0 := by
      rw [hB_eval0]; simp [t2, show ¬ (m - 2 < m - 3) by omega, show m - 2 ≠ m - 3 by omega, h10]
    rw [hA, hB0, hC, hD, hE, hF]
    dsimp [c1, a, e, t3, t2]
    push_cast
    split_ifs <;> ring
  have hsum1 : (∑ q ∈ I, B q.1 q.2) 1 = ((c2 + a + e : ℕ) : ZMod m) := by
    rw [Finset.sum_apply, hsplit_sum (fun q => (B q.1 q.2) 1)]
    have hA : (∑ t : Fin (m - 3),
        if (⟨t.1, by omega⟩, (0 : Fin 2)) ∈ I then (B ⟨t.1, by omega⟩ 0) 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [hB_eval1]; simp [show (t.1 : ℕ) ≤ m - 3 by omega]
    have hB1 : (∑ t : Fin (m - 3),
        if (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I then (B ⟨t.1, by omega⟩ 1) 1 else 0) =
        ((Finset.univ.filter fun t : Fin (m - 3) => (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I).card : ZMod m) := by
      have hcon : ∀ t : Fin (m - 3),
          (if (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I then (B ⟨t.1, by omega⟩ 1) 1 else 0) =
            if (⟨t.1, by omega⟩, (1 : Fin 2)) ∈ I then 1 else 0 := fun t => by
        rw [hB_eval1]; simp [show (t.1 : ℕ) ≤ m - 3 by omega, h10]
      simp_rw [hcon]; rw [← Finset.sum_filter]; simp
    have hC : (if (t3, (0 : Fin 2)) ∈ I then (B t3 0) 1 else 0) = 0 := by
      rw [hB_eval1]; simp [t3]
    have hD : (if (t3, (1 : Fin 2)) ∈ I then (B t3 1) 1 else 0) =
        if (t3, (1 : Fin 2)) ∈ I then 1 else 0 := by
      rw [hB_eval1]; simp [t3, h10]
    have hE : (if (t2, (0 : Fin 2)) ∈ I then (B t2 0) 1 else 0) =
        if (t2, (0 : Fin 2)) ∈ I then 1 else 0 := by
      rw [hB_eval1]; simp [t2, show ¬ (m - 2 ≤ m - 3) by omega]
    have hF : (if (t2, (1 : Fin 2)) ∈ I then (B t2 1) 1 else 0) =
        if (t2, (1 : Fin 2)) ∈ I then 1 else 0 := by
      rw [hB_eval1]; simp [t2, show ¬ (m - 2 ≤ m - 3) by omega]
    rw [hA, hB1, hC, hD, hE, hF]
    dsimp [c2, a, e, t3, t2]
    push_cast
    split_ifs <;> ring
  have h0 := congrFun hsum 0
  have h1 := congrFun hsum 1
  rw [hsum0] at h0
  rw [hsum1] at h1
  simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have : NeZero m := ⟨by omega⟩
  have hdiv : m ∣ (c2 + a + e) := (ZMod.natCast_eq_zero_iff (c2 + a + e) m).mp h1
  have hle_m : c2 + a + e ≤ m := by omega
  rcases Nat.eq_zero_or_pos (c2 + a + e) with hzero | hpos
  · have ha0 : a = 0 := by omega
    have he0 : e = 0 := by omega
    rw [ha0, he0, add_zero, Nat.cast_zero, sub_zero] at h0
    have heq_val := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : c1 < m),
      ZMod.val_natCast_of_lt (by omega : m - 1 < m)] at heq_val
    omega
  · have hm_le : m ≤ c2 + a + e := Nat.le_of_dvd hpos hdiv
    have ha1 : a = 1 := by omega
    have he1 : e = 1 := by omega
    rw [ha1, he1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h0
    have heq_val := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : c1 < m),
      ZMod.val_natCast_of_lt (by omega : m - 1 < m)] at heq_val
    omega

end Corollary3

/-! ### Section 5: Corollary 13 (List version over `𝔽_p` for ALL primes `p ≥ 2`) -/

section Corollary13

/-- **Corollary 13** (Section 8, p. 9 of `Additive_Bases_Complete.pdf`):
    For EVERY prime `p ≥ 2` (including `p = 2`), nonempty coefficient lists `X_j ⊆ 𝔽_p`,
    and `a₁, ..., aₘ ∈ 𝔽_p^n` satisfying `∑_{a_j ∉ V⊥} (|X_j| - 1) ≥ (2 dim V - 1)(p - 1)`
    for every nonzero subspace `V ≤ 𝔽_p^n`, the list sum `∑ X_j a_j` fills `𝔽_p^n`. -/
theorem corollary_lists_prime_field {p n m : ℕ} (hp : p.Prime)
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
  let M_exp : Matrix (Fin n) (Fin m') (ZMod p) := Matrix.of fun i q => a (e q).1 i
  have hdim : Module.finrank (ZMod p) (rowSpace M_exp) = n := by
    change Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i => fun q => M_exp i q)) = n
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hBU' : 2 * (p - 1) * Module.finrank (ZMod p) (rowSpace M_exp) < BU p (rowSpace M_exp) + p := by
    rw [hdim]; exact hBU
  have hsupp := (BU_gt_iff hp.two_le (rowSpace M_exp)).mp hBU'
  have hprod_dp := corollary_one_layer_support hp (fun i q => M_exp i q) hli hsupp
  have hprod_dp' : (∏ i : Fin n, (divPow (fun q => a (e q).1 i) 1) ^ (p - 1)) ≠ 0 := hprod_dp
  have hprod : prodPow p (fun i q => a (e q).1 i) ≠ 0 := by
    simpa only [prodPow, ← divPow_one] using hprod_dp'
  exact corollary8_from_product hp a X hX e hprod

end Corollary13

/-! ### Section 6: Corollary 14 (`(p - 1)`-bounded combinations & lower bound `K_alg(p^2) ≥ p + 2`) -/

section Corollary14

private lemma mul_geomSum_eq_pow_sub_one (p m : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ t ∈ Finset.range m, p ^ t) = p ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hp
      have hpm1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p hp
      zify [hp, hpm, hpm1]
      rw [pow_succ']
      ring

private lemma p_sub_one_mul_div_geom (p k : ℕ) (hp : 2 ≤ p) (_hk : 1 ≤ k) :
    (p - 1) * (2 * ((p ^ k - 1) / (p - 1)) + (p ^ (k - 1) - 1) / (p - 1)) =
      2 * p ^ k + p ^ (k - 1) - 3 := by
  have hp1 : 1 ≤ p := by omega
  have h1 : (∑ t ∈ Finset.range k, p ^ t) * (p - 1) = p ^ k - 1 := by
    rw [mul_comm]; exact mul_geomSum_eq_pow_sub_one p k hp1
  have h2 : (∑ t ∈ Finset.range (k - 1), p ^ t) * (p - 1) = p ^ (k - 1) - 1 := by
    rw [mul_comm]; exact mul_geomSum_eq_pow_sub_one p (k - 1) hp1
  have hd1 : (p ^ k - 1) / (p - 1) = ∑ t ∈ Finset.range k, p ^ t := by
    rw [← h1, Nat.mul_div_cancel _ (by omega)]
  have hd2 : (p ^ (k - 1) - 1) / (p - 1) = ∑ t ∈ Finset.range (k - 1), p ^ t := by
    rw [← h2, Nat.mul_div_cancel _ (by omega)]
  rw [hd1, hd2, mul_add]
  have ha : (p - 1) * (2 * ∑ t ∈ Finset.range k, p ^ t) = 2 * (p ^ k - 1) := by
    calc
      (p - 1) * (2 * ∑ t ∈ Finset.range k, p ^ t)
          = 2 * ((p - 1) * ∑ t ∈ Finset.range k, p ^ t) := by ring
      _ = 2 * (p ^ k - 1) := by rw [mul_geomSum_eq_pow_sub_one p k hp1]
  have hb : (p - 1) * ∑ t ∈ Finset.range (k - 1), p ^ t = p ^ (k - 1) - 1 :=
    mul_geomSum_eq_pow_sub_one p (k - 1) hp1
  rw [ha, hb]
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  have hpk1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow (k - 1) p (by omega)
  omega

private lemma p_sub_one_mul_delta (p k : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ((p ^ k - 1) / (p - 1)) = p ^ k - 1 := by
  have hp1 : 1 ≤ p := by omega
  have h1 : (∑ t ∈ Finset.range k, p ^ t) * (p - 1) = p ^ k - 1 := by
    rw [mul_comm]; exact mul_geomSum_eq_pow_sub_one p k hp1
  rw [← h1, Nat.mul_div_cancel _ (by omega), mul_comm]

/-- **Corollary 14** (upper bound, p. 10 of `Additive_Bases_Complete.pdf`):
    Let `K_B = 2(p^k - 1)/(p - 1) + (p^{k-1} - 1)/(p - 1)` and `Δ_B = (p^k - 1)/(p - 1)`.
    Deleting at most `Δ_B` elements from `K_B` direct-sum bases of `G = PGroupModel p lvl`
    (`1 ≤ lvl i ≤ k`) yields exponents `α_a ∈ {0, ..., p - 1}` with `∑ α_a = N_G` such that
    `∏_a ([v'_a] - 1)^{α_a} = c • Σ_G` (`c ≠ 0`), so every `y ∈ G` is a combination `∑ t_a v'_a`
    with `0 ≤ t_a ≤ α_a ≤ p - 1`, for all perturbations `v'_a = λ_a v_a + p w_a` (`p ∤ λ_a`). -/
theorem corollary_p_sub_one_combinations {p k N₁ m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {lvl : Fin N₁ → ℕ} (hlvl_ge : ∀ i, 1 ≤ lvl i) (hlvl_le : ∀ i, lvl i ≤ k)
    (B : Fin (2 * ((p ^ k - 1) / (p - 1)) + (p ^ (k - 1) - 1) / (p - 1)) →
      Fin N₁ → PGroupModel p lvl)
    (hB : ∀ t, IsDirectSumBasis (B t))
    (del : Finset (Fin (2 * ((p ^ k - 1) / (p - 1)) + (p ^ (k - 1) - 1) / (p - 1)) × Fin N₁))
    (hdel : del.card ≤ (p ^ k - 1) / (p - 1))
    (e : Fin m ≃
      {q : Fin (2 * ((p ^ k - 1) / (p - 1)) + (p ^ (k - 1) - 1) / (p - 1)) × Fin N₁ //
        q ∈ (Finset.univ : Finset _) \ del}) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ∃ α : Fin m → ℕ, (∀ a, α a ≤ p - 1) ∧ (∑ a : Fin m, α a = groupNilpDeg p lvl) ∧
      ∀ (w : Fin m → PGroupModel p lvl) (lam : Fin m → ℤ),
        (∀ a, α a ≠ 0 → ¬ ((p : ℤ) ∣ lam a)) →
        (∃ c : ZMod p, c ≠ 0 ∧
          ∏ a : Fin m, (AddMonoidAlgebra.single (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a)
            (1 : ZMod p) - 1) ^ (α a) = c • sigmaG (PGroupModel p lvl) p) ∧
        (∀ y : PGroupModel p lvl, ∃ t : Fin m → ℕ, (∀ a, t a ≤ α a) ∧
          ∑ a : Fin m, (t a : ℤ) • (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a) = y) := by
  intro _
  let K_B := 2 * ((p ^ k - 1) / (p - 1)) + (p ^ (k - 1) - 1) / (p - 1)
  have hKB_mul : (p - 1) * K_B = 2 * p ^ k + p ^ (k - 1) - 3 :=
    p_sub_one_mul_div_geom p k hp.two_le hk
  have hDB_mul : (p - 1) * ((p ^ k - 1) / (p - 1)) = p ^ k - 1 :=
    p_sub_one_mul_delta p k hp.two_le
  let b : ℕ := 2 * p ^ k + p ^ (k - 1) - 3
  have hKB_mul' : K_B * (p - 1) = b := by rw [mul_comm]; exact hKB_mul
  let e_rep : Fin b ≃ Fin K_B × Fin (p - 1) :=
    (finCongr hKB_mul'.symm).trans finProdFinEquiv.symm
  let B_rep : Fin b → Fin N₁ → PGroupModel p lvl := fun t' => B (e_rep t').1
  have hB_rep : ∀ t', IsDirectSumBasis (B_rep t') := fun t' => hB (e_rep t').1
  let del_rep : Finset (Fin b × Fin N₁) :=
    Finset.univ.filter fun q : Fin b × Fin N₁ => ((e_rep q.1).1, q.2) ∈ del
  have hdel_rep_card : del_rep.card ≤ p ^ k - 1 := by
    have hbij : del_rep.card = (p - 1) * del.card := by
      have hs : ((del.sigma fun _ => (Finset.univ : Finset (Fin (p - 1)))).card) =
          (p - 1) * del.card := by
        simp [Finset.card_sigma, mul_comm]
      rw [← hs]
      refine Finset.card_bij
        (fun (q : Fin b × Fin N₁) _ => ⟨((e_rep q.1).1, q.2), (e_rep q.1).2⟩) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_sigma]
        exact ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩
      · intro q₁ _ q₂ _ heq
        have h12 : ((e_rep q₁.1).1, q₁.2) = ((e_rep q₂.1).1, q₂.2) :=
          (Sigma.mk.inj_iff.mp heq).1
        rcases Prod.mk.inj h12 with ⟨h1, h2⟩
        have h3 : (e_rep q₁.1).2 = (e_rep q₂.1).2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have ht : q₁.1 = q₂.1 := e_rep.injective (Prod.ext h1 h3)
        exact Prod.ext ht h2
      · intro ⟨⟨t, i⟩, s⟩ hs
        rw [Finset.mem_sigma] at hs
        refine ⟨(e_rep.symm (t, s), i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hs.1
        · simp
    rw [hbij]
    exact (Nat.mul_le_mul_left (p - 1) hdel).trans_eq hDB_mul
  let Idx_rep := {q : Fin b × Fin N₁ // q ∈ (Finset.univ : Finset (Fin b × Fin N₁)) \ del_rep}
  let m_rep := Fintype.card Idx_rep
  let e'_rep : Fin m_rep ≃ Idx_rep := (Fintype.equivFin Idx_rep).symm
  obtain ⟨J_rep, hJ_card, hJ⟩ := theorem_main_pgroup hp hk hlvl_ge hlvl_le
    B_rep hB_rep del_rep hdel_rep_card e'_rep
  let proj : Fin m_rep → Fin m := fun q =>
    e.symm ⟨((e_rep (e'_rep q).1.1).1, (e'_rep q).1.2), by
      have hnot := (Finset.mem_sdiff.mp (e'_rep q).2).2
      rw [Finset.mem_filter] at hnot
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hnot ⟨Finset.mem_univ _, hmem⟩⟩⟩
  have hproj_v : ∀ q : Fin m_rep, B_rep (e'_rep q).1.1 (e'_rep q).1.2 = B (e (proj q)).1.1 (e (proj q)).1.2 := by
    intro q
    have hp1 : (e (proj q)).1 = ((e_rep (e'_rep q).1.1).1, (e'_rep q).1.2) :=
      congrArg Subtype.val (e.apply_symm_apply _)
    simp [B_rep, hp1]
  have hfib_le : ∀ a : Fin m, (Finset.univ.filter fun q : Fin m_rep => proj q = a).card ≤ p - 1 := by
    intro a
    calc
      (Finset.univ.filter fun q : Fin m_rep => proj q = a).card
          ≤ (Finset.univ : Finset (Fin (p - 1))).card := by
            refine Finset.card_le_card_of_injOn
              (fun q => (e_rep (e'_rep q).1.1).2) (fun _ _ => Finset.mem_univ _) ?_
            intro q₁ hq₁ q₂ hq₂ hs
            have hp1 : (e (proj q₁)).1 = (e (proj q₂)).1 := by
              rw [(Finset.mem_filter.mp hq₁).2, (Finset.mem_filter.mp hq₂).2]
            have hfst : (e_rep (e'_rep q₁).1.1).1 = (e_rep (e'_rep q₂).1.1).1 := by
              have ha₁ := congrArg (fun x => (e x).1.1) (Finset.mem_filter.mp hq₁).2
              have ha₂ := congrArg (fun x => (e x).1.1) (Finset.mem_filter.mp hq₂).2
              have he1 : (e (proj q₁)).1.1 = (e_rep (e'_rep q₁).1.1).1 :=
                congrArg (fun z => z.1.1) (e.apply_symm_apply _)
              have he2 : (e (proj q₂)).1.1 = (e_rep (e'_rep q₂).1.1).1 :=
                congrArg (fun z => z.1.1) (e.apply_symm_apply _)
              rw [he1] at ha₁; rw [he2] at ha₂; rw [ha₁, ha₂]
            have hsnd : (e'_rep q₁).1.2 = (e'_rep q₂).1.2 := by
              have hb₁ := congrArg (fun x => (e x).1.2) (Finset.mem_filter.mp hq₁).2
              have hb₂ := congrArg (fun x => (e x).1.2) (Finset.mem_filter.mp hq₂).2
              have he1 : (e (proj q₁)).1.2 = (e'_rep q₁).1.2 :=
                congrArg (fun z => z.1.2) (e.apply_symm_apply _)
              have he2 : (e (proj q₂)).1.2 = (e'_rep q₂).1.2 :=
                congrArg (fun z => z.1.2) (e.apply_symm_apply _)
              rw [he1] at hb₁; rw [he2] at hb₂; rw [hb₁, hb₂]
            have ht : (e'_rep q₁).1.1 = (e'_rep q₂).1.1 := e_rep.injective (Prod.ext hfst hs)
            exact e'_rep.injective (Subtype.ext (Prod.ext ht hsnd))
      _ = p - 1 := by simp
  let α : Fin m → ℕ := fun a => (J_rep.filter fun q => proj q = a).card
  refine ⟨α, fun a => ?_, ?_, fun w lam hlam => ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J_rep))).trans
      (hfib_le a)
  · simp_rw [α]
    rw [← Finset.card_eq_sum_card_fiberwise (f := proj) (s := J_rep) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), hJ_card]
  · let lam_rep : Fin m_rep → ℤ := fun q => if q ∈ J_rep then lam (proj q) else 1
    have hlam_rep : ∀ q ∈ J_rep, ¬ ((p : ℤ) ∣ lam_rep q) := by
      intro q hq
      have hα_nz : α (proj q) ≠ 0 := by
        have hmem : q ∈ J_rep.filter (fun q' => proj q' = proj q) :=
          Finset.mem_filter.mpr ⟨hq, rfl⟩
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨q, hmem⟩)
      simpa [lam_rep, hq] using hlam (proj q) hα_nz
    obtain ⟨⟨c, hc_nz, hprod⟩, hbas⟩ := hJ (fun q => w (proj q)) lam_rep hlam_rep
    refine ⟨⟨c, hc_nz, ?_⟩, ?_⟩
    · rw [← hprod, ← Finset.prod_fiberwise J_rep proj]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun q hq => ?_
      rcases Finset.mem_filter.mp hq with ⟨hqJ, hqa⟩
      simp only [lam_rep, ite_eq_left hqJ, hproj_v q, hqa]
    · intro y
      obtain ⟨I, hIJ, hIy⟩ := hbas y
      let t : Fin m → ℕ := fun a => (I.filter fun q => proj q = a).card
      refine ⟨t, fun a => Finset.card_le_card (Finset.filter_subset_filter _ hIJ), ?_⟩
      rw [← hIy, ← Finset.sum_fiberwise I proj]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfib_sum :
          (∑ q ∈ I.filter (fun q => proj q = a),
              (lam_rep q • B_rep (e'_rep q).1.1 (e'_rep q).1.2 + (p : ℤ) • w (proj q))) =
            ∑ _ ∈ I.filter (fun q => proj q = a),
              (lam a • B (e a).1.1 (e a).1.2 + (p : ℤ) • w a) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_filter.mp hq with ⟨hqI, hqa⟩
        have hqJ : q ∈ J_rep := hIJ hqI
        simp [lam_rep, hqJ, hproj_v q, hqa]
      rw [hfib_sum, Finset.sum_const, ← natCast_zsmul]

private lemma prime_dvd_factorial_iff {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, p ∣ n.factorial ↔ p ≤ n
  | 0 => by
      have hp2 := hp.two_le
      simp only [Nat.factorial_zero, Nat.dvd_one, show ¬ p ≤ 0 by omega, iff_false]
      omega
  | n + 1 => by
      rw [Nat.factorial_succ, hp.dvd_mul, prime_dvd_factorial_iff hp n]
      constructor
      · rintro (h | h)
        · exact Nat.le_of_dvd (Nat.succ_pos n) h
        · omega
      · intro hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · left; exact dvd_refl _
        · right; omega

private lemma prime_dvd_central_binomial {p : ℕ} (hp : p.Prime) :
    p ∣ Nat.choose (2 * (p - 1)) (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : p - 1 ≤ 2 * (p - 1))
  have hsub : 2 * (p - 1) - (p - 1) = p - 1 := by omega
  rw [hsub] at hmul
  have hdvd_fac : p ∣ (2 * (p - 1)).factorial :=
    (prime_dvd_factorial_iff hp (2 * (p - 1))).mpr (by omega)
  rw [← hmul] at hdvd_fac
  have hndvd : ¬ p ∣ (p - 1).factorial := by
    rw [prime_dvd_factorial_iff hp (p - 1)]; omega
  rcases hp.dvd_mul.mp hdvd_fac with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · exact h1
    · exact absurd h2 hndvd
  · exact absurd h3 hndvd

/-- **Corollary 14 (lower bound `K_alg(p^2) ≥ p + 2`)**:
    On `G = (ZMod (p^2))^2`, there exist `p + 1` direct-sum bases such that for every
    exponent assignment `α` bounded by `p - 1` of total weight `groupNilpDeg p (fun _ => 2) = 2(p^2 - 1)`,
    the group-ring product `∏_a ([v_a] - 1)^{α_a}` vanishes in `𝔽_p[G]`. -/
theorem corollary_p_sub_one_lower_bound {p : ℕ} (hp : p.Prime) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let lvl : Fin 2 → ℕ := fun _ => 2
    ∃ B : Fin (p + 1) → Fin 2 → PGroupModel p lvl,
      (∀ t, IsDirectSumBasis (B t)) ∧
      ∀ α : Fin (p + 1) × Fin 2 → ℕ,
        (∀ q, α q ≤ p - 1) →
        (∑ q : Fin (p + 1) × Fin 2, α q = groupNilpDeg p lvl) →
        ∏ q : Fin (p + 1) × Fin 2,
          (AddMonoidAlgebra.single (B q.1 q.2) (1 : ZMod p) - 1) ^ (α q) = 0 := by
  intro _ lvl
  have hp2 : 2 ≤ p := hp.two_le
  have hq_gt1 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp.one_lt
  let e0 : PGroupModel p lvl := Pi.single 0 1
  let e1 : PGroupModel p lvl := Pi.single 1 1
  let b0 : Fin 2 → PGroupModel p lvl := fun j => if j = 0 then e0 else e1
  let b1 : Fin 2 → PGroupModel p lvl := fun j => if j = 0 then e0 else e0 + e1
  let b2 : Fin 2 → PGroupModel p lvl := fun j => if j = 0 then e1 else e0 + e1
  let B : Fin (p + 1) → Fin 2 → PGroupModel p lvl := fun t =>
    if (t : ℕ) < p - 1 then b0
    else if (t : ℕ) = p - 1 then b1
    else b2
  have hB0 : IsDirectSumBasis b0 := by
    refine ⟨fun _ => p ^ 2, fun _ => hq_gt1, AddEquiv.refl _, fun a => ?_⟩
    fin_cases a <;> simp [b0, e0, e1]
  have hB1 : IsDirectSumBasis b1 := by
    let φ : PGroupModel p lvl ≃+ PGroupModel p lvl :=
      { toFun := fun x => x 0 • e0 + x 1 • (e0 + e1)
        invFun := fun y => fun j => if j = 0 then y 0 - y 1 else y 1
        left_inv := fun x => by
          ext j; fin_cases j <;> simp [e0, e1]
        right_inv := fun y => by
          ext j; fin_cases j <;> simp [e0, e1]
        map_add' := fun x y => by
          ext j; fin_cases j <;> simp [e0, e1]; ring }
    refine ⟨fun _ => p ^ 2, fun _ => hq_gt1, φ, fun a => ?_⟩
    fin_cases a
    · ext j; fin_cases j <;> simp [φ, b1, e0, e1]
    · ext j; fin_cases j <;> simp [φ, b1, e0, e1]
  have hB2 : IsDirectSumBasis b2 := by
    let φ : PGroupModel p lvl ≃+ PGroupModel p lvl :=
      { toFun := fun x => x 0 • e1 + x 1 • (e0 + e1)
        invFun := fun y => fun j => if j = 0 then y 1 - y 0 else y 0
        left_inv := fun x => by
          ext j; fin_cases j <;> simp [e0, e1]
        right_inv := fun y => by
          ext j; fin_cases j <;> simp [e0, e1]
        map_add' := fun x y => by
          ext j; fin_cases j <;> simp [e0, e1]; ring }
    refine ⟨fun _ => p ^ 2, fun _ => hq_gt1, φ, fun a => ?_⟩
    fin_cases a
    · ext j; fin_cases j <;> simp [φ, b2, e0, e1]
    · ext j; fin_cases j <;> simp [φ, b2, e0, e1]
  refine ⟨B, fun t => by dsimp [B]; split_ifs <;> assumption, fun α hα_le hα_sum => ?_⟩
  have hdeg_eq : groupNilpDeg p lvl = ∑ _ : Fin (p + 1) × Fin 2, (p - 1) := by
    have hmul : (2 * (p + 1)) * (p - 1) = 2 * (p ^ 2 - 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
      ring
    calc
      groupNilpDeg p lvl = 2 * (p ^ 2 - 1) := by simp [groupNilpDeg, lvl, two_mul]
      _ = (2 * (p + 1)) * (p - 1) := hmul.symm
      _ = ∑ _ : Fin (p + 1) × Fin 2, (p - 1) := by simp [mul_comm]
  have hα_const : ∀ q : Fin (p + 1) × Fin 2, α q = p - 1 := by
    have hsum_eq : ∑ q : Fin (p + 1) × Fin 2, α q = ∑ _ : Fin (p + 1) × Fin 2, (p - 1) :=
      hα_sum.trans hdeg_eq
    intro q
    exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hα_le x)).mp hsum_eq q (Finset.mem_univ q)
  simp_rw [hα_const]
  let equivT := groupRingEquivTruncPoly hp lvl
  apply equivT.injective
  rw [map_zero, map_prod]
  let t0 := TruncPoly.tVar (p := p) (lvl := lvl) 0
  let t1 := TruncPoly.tVar (p := p) (lvl := lvl) 1
  have hsingle : ∀ v : PGroupModel p lvl,
      equivT (AddMonoidAlgebra.single v (1 : ZMod p) - 1) = TruncPoly.evalTrunc v - 1 := by
    intro v
    change toTruncPoly hp lvl (AddMonoidAlgebra.single v (1 : ZMod p) - 1) = TruncPoly.evalTrunc v - 1
    rw [map_sub, map_one, toTruncPoly_single, one_smul]
  have hev0 : TruncPoly.evalTrunc e0 = 1 + t0 := by
    simp only [TruncPoly.evalTrunc]
    rw [Fin.prod_univ_two]
    have h0 : (e0 0).val = 1 := by
      have : Fact (1 < p ^ 2) := ⟨hq_gt1⟩
      simp [e0, lvl, ZMod.val_one]
    have h1 : (e0 1).val = 0 := by simp [e0]
    rw [h0, h1, pow_one, pow_zero, mul_one]
  have hev1 : TruncPoly.evalTrunc e1 = 1 + t1 := by
    simp only [TruncPoly.evalTrunc]
    rw [Fin.prod_univ_two]
    have h0 : (e1 0).val = 0 := by simp [e1]
    have h1 : (e1 1).val = 1 := by
      have : Fact (1 < p ^ 2) := ⟨hq_gt1⟩
      simp [e1, lvl, ZMod.val_one]
    rw [h0, h1, pow_zero, pow_one, one_mul]
  have hev01 : TruncPoly.evalTrunc (e0 + e1) = (1 + t0) * (1 + t1) := by
    have hmul : AddMonoidAlgebra.single (e0 + e1) (1 : ZMod p) =
        AddMonoidAlgebra.single e0 (1 : ZMod p) * AddMonoidAlgebra.single e1 (1 : ZMod p) := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h1 := congrArg equivT hmul
    rw [map_mul] at h1
    simpa [equivT, groupRingEquivTruncPoly, toTruncPoly_single, hev0, hev1] using h1
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  have hb0_prod : (∏ j : Fin 2, equivT (AddMonoidAlgebra.single (b0 j) (1 : ZMod p) - 1) ^ (p - 1)) =
      t0 ^ (p - 1) * t1 ^ (p - 1) := by
    rw [Fin.prod_univ_two]
    simp only [b0, ↓reduceIte, h10, hsingle, hev0, hev1, add_sub_cancel_left]
  have hb1_prod : (∏ j : Fin 2, equivT (AddMonoidAlgebra.single (b1 j) (1 : ZMod p) - 1) ^ (p - 1)) =
      t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1) := by
    rw [Fin.prod_univ_two]
    simp only [b1, ↓reduceIte, h10, hsingle, hev0, hev01, add_sub_cancel_left]
    congr 2; ring
  have hb2_prod : (∏ j : Fin 2, equivT (AddMonoidAlgebra.single (b2 j) (1 : ZMod p) - 1) ^ (p - 1)) =
      t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1) := by
    rw [Fin.prod_univ_two]
    simp only [b2, ↓reduceIte, h10, hsingle, hev1, hev01, add_sub_cancel_left]
    congr 2; ring
  have hprod_eq :
      (∏ q : Fin (p + 1) × Fin 2, equivT ((AddMonoidAlgebra.single (B q.1 q.2) (1 : ZMod p) - 1) ^ (p - 1))) =
        t0 ^ (p ^ 2 - p) * t1 ^ (p ^ 2 - p) * (t0 + t1 + t0 * t1) ^ (2 * (p - 1)) := by
    rw [Fintype.prod_prod_type]
    have hpow_fac : ∀ t : Fin (p + 1),
        (∏ j : Fin 2, equivT ((AddMonoidAlgebra.single (B t j) (1 : ZMod p) - 1) ^ (p - 1))) =
          if (t : ℕ) < p - 1 then t0 ^ (p - 1) * t1 ^ (p - 1)
          else if (t : ℕ) = p - 1 then t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)
          else t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1) := by
      intro t
      dsimp [B]
      split_ifs with h1 h2
      · simpa [map_pow] using hb0_prod
      · simpa [map_pow] using hb1_prod
      · simpa [map_pow] using hb2_prod
    simp_rw [hpow_fac]
    let t_p1 : Fin (p + 1) := ⟨p - 1, by omega⟩
    let t_p : Fin (p + 1) := ⟨p, by omega⟩
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (p + 1) => (t : ℕ) < p - 1)]
    have hpart1 :
        (∏ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => (t : ℕ) < p - 1),
            if (t : ℕ) < p - 1 then t0 ^ (p - 1) * t1 ^ (p - 1)
            else if (t : ℕ) = p - 1 then t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)
            else t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)) =
          (t0 ^ (p - 1) * t1 ^ (p - 1)) ^ (p - 1) := by
      have hcon : ∀ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => (t : ℕ) < p - 1),
          (if (t : ℕ) < p - 1 then t0 ^ (p - 1) * t1 ^ (p - 1)
           else if (t : ℕ) = p - 1 then t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)
           else t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)) =
            t0 ^ (p - 1) * t1 ^ (p - 1) := fun t ht => by
        rw [ite_eq_left (Finset.mem_filter.mp ht).2]
      rw [Finset.prod_congr rfl hcon, Finset.prod_const]
      congr 1
      have hcard_eq : (Finset.univ.filter (fun t : Fin (p + 1) => (t : ℕ) < p - 1)).card = p - 1 := by
        conv_rhs => rw [← Finset.card_range (p - 1)]
        refine Finset.card_bij (fun t _ => (t : ℕ)) ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          exact ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
      exact hcard_eq
    have hpart2 :
        (∏ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => ¬ (t : ℕ) < p - 1),
            if (t : ℕ) < p - 1 then t0 ^ (p - 1) * t1 ^ (p - 1)
            else if (t : ℕ) = p - 1 then t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)
            else t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)) =
          (t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)) *
          (t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)) := by
      have hset : Finset.univ.filter (fun t : Fin (p + 1) => ¬ (t : ℕ) < p - 1) = {t_p1, t_p} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, t_p1, t_p]
        omega
      rw [hset, Finset.prod_pair (by intro h; have := congrArg Fin.val h; dsimp [t_p1, t_p] at this; omega)]
      simp [t_p1, t_p, Nat.ne_of_gt (by omega : p - 1 < p)]
    rw [hpart1, hpart2, mul_pow, ← pow_mul, ← pow_mul]
    have hexp_eq : (p - 1) * (p - 1) + (p - 1) = p ^ 2 - p := by
      zify [show 1 ≤ p by omega, (show p ≤ p ^ 2 by nlinarith)]
      ring
    calc
      t0 ^ ((p - 1) * (p - 1)) * t1 ^ ((p - 1) * (p - 1)) *
          (t0 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1) * (t1 ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)))
          = t0 ^ ((p - 1) * (p - 1) + (p - 1)) * t1 ^ ((p - 1) * (p - 1) + (p - 1)) *
              ((t0 + t1 + t0 * t1) ^ (p - 1) * (t0 + t1 + t0 * t1) ^ (p - 1)) := by
            rw [pow_add, pow_add]; ring
      _ = t0 ^ (p ^ 2 - p) * t1 ^ (p ^ 2 - p) * (t0 + t1 + t0 * t1) ^ (2 * (p - 1)) := by
            rw [hexp_eq, ← pow_add, two_mul]
  rw [hprod_eq]
  have hsum_add : t0 + t1 + t0 * t1 = (t0 + t1) + t0 * t1 := rfl
  rw [hsum_add, add_pow, Finset.mul_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc_le : c ≤ 2 * (p - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  rw [add_pow]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hcj : c = 2 * (p - 1) ∧ j = p - 1
  · rcases hcj with ⟨rfl, rfl⟩
    have hch : (((2 * (p - 1)).choose (p - 1) : ℕ) : TruncPoly p lvl) = 0 := by
      have hd := prime_dvd_central_binomial hp
      have hz : ((Nat.choose (2 * (p - 1)) (p - 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hd
      have hcast : ((Nat.choose (2 * (p - 1)) (p - 1) : ℕ) : TruncPoly p lvl) =
          ((Nat.choose (2 * (p - 1)) (p - 1) : ℕ) : ZMod p) • (1 : TruncPoly p lvl) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_one]
      rw [hcast, hz, zero_smul]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [← mul_assoc]
    have hm1 : t0 ^ (p ^ 2 - p) * t1 ^ (p ^ 2 - p) *
        (t0 ^ (p - 1) * t1 ^ (2 * (p - 1) - (p - 1))) *
        ↑((2 * (p - 1)).choose (p - 1)) = 0 := by
      rw [hch, mul_zero]
    exact hm1
  · have hvan : p ^ 2 ≤ (p ^ 2 - p) + j + (2 * (p - 1) - c) ∨
        p ^ 2 ≤ (p ^ 2 - p) + (c - j) + (2 * (p - 1) - c) := by
      have hp_sq : 2 * p ≤ p ^ 2 + p := by nlinarith
      omega
    have hterm_eq :
        t0 ^ (p ^ 2 - p) * t1 ^ (p ^ 2 - p) *
            (t0 ^ j * t1 ^ (c - j) * ↑(c.choose j) * (t0 * t1) ^ (2 * (p - 1) - c) *
              ↑((2 * (p - 1)).choose c)) =
          (t0 ^ ((p ^ 2 - p) + j + (2 * (p - 1) - c)) *
            t1 ^ ((p ^ 2 - p) + (c - j) + (2 * (p - 1) - c))) *
            (↑(c.choose j) * ↑((2 * (p - 1)).choose c)) := by
      rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
      ring
    rw [hterm_eq]
    rcases hvan with h0 | h1
    · have ht0_zero : t0 ^ ((p ^ 2 - p) + j + (2 * (p - 1) - c)) = 0 := by
        have hsub : (p ^ 2 - p) + j + (2 * (p - 1) - c) =
            p ^ 2 + ((p ^ 2 - p) + j + (2 * (p - 1) - c) - p ^ 2) := by omega
        rw [hsub, pow_add, TruncPoly.tVar_pow_eq_zero, zero_mul]
      rw [ht0_zero, zero_mul, zero_mul]
    · have ht1_zero : t1 ^ ((p ^ 2 - p) + (c - j) + (2 * (p - 1) - c)) = 0 := by
        have hsub : (p ^ 2 - p) + (c - j) + (2 * (p - 1) - c) =
            p ^ 2 + ((p ^ 2 - p) + (c - j) + (2 * (p - 1) - c) - p ^ 2) := by omega
        rw [hsub, pow_add, TruncPoly.tVar_pow_eq_zero, zero_mul]
      rw [ht1_zero, mul_zero, zero_mul]

end Corollary14

end AdditiveBases.PrimePower
