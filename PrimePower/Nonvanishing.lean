module

/-
  PrimePower/Nonvanishing.lean
  Sections 7 & 7.1 of `Additive_Bases_Complete.pdf`:
  - `tEvalLastHom`, `tPartialTau`, `tCohomVanishes_partialTau`: partial parameter complexes `C_{k+1}^i`
  - `layerProd`, `towerProd`, `towerProd_eq_divPow_prod`: tower divided-power products
  - Theorem 4 (`tower_prod_ne_zero` and `tower_prod_divPow_ne_zero`): nonvanishing of `P_{k+1}`
    under prefix sharpness `B_r = 2 D_{r-1}` (`1 ≤ r ≤ k`) and `B_{k+1} > 2 D_k - p^{k+1}`
  - Corollary 5 (`corollary_one_layer_support`): `k = 0` support-condition nonvanishing
  - Section 7.1 (`annihilator_low_degree`): low-degree annihilator characterization `f * N(U) = 0 ↔ f ∈ (u₁, ..., uₙ)`.
-/
public import PrimePower.FirstWeight

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases.PrimePower

section PartialComplex

/-! ### Partial parameter complexes `C_{k+1}^i` -/

/-- Evaluate the last variable `X (Fin.last i)` to `0` and keep `X j.castSucc ↦ X j`. -/
def tEvalLastHom (K : Type*) [CommRing K] (i : ℕ) :
    MvPolynomial (Fin (i + 1)) K →+* MvPolynomial (Fin i) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)

@[simp] lemma tEvalLastHom_C (K : Type*) [CommRing K] (i : ℕ) (c : K) :
    tEvalLastHom K i (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [tEvalLastHom]

@[simp] lemma tEvalLastHom_X_last (K : Type*) [CommRing K] (i : ℕ) :
    tEvalLastHom K i (MvPolynomial.X (Fin.last i)) = 0 := by
  simp [tEvalLastHom]

@[simp] lemma tEvalLastHom_X_castSucc (K : Type*) [CommRing K] (i : ℕ) (j : Fin i) :
    tEvalLastHom K i (MvPolynomial.X j.castSucc) = MvPolynomial.X j := by
  simp [tEvalLastHom]

/-- Parameter tuple `τ_i` for `C_{k+1}^i`: first `i` variables free, remaining zero. -/
def tPartialTau (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) : Fin n → MvPolynomial (Fin i) K :=
  fun j => if h : (j : ℕ) < i then MvPolynomial.X ⟨(j : ℕ), h⟩ else 0

lemma tEvalLastHom_tPartialTau (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) (j : Fin n) :
    tEvalLastHom K i (tPartialTau K (i + 1) j) = tPartialTau K i j := by
  unfold tPartialTau
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) < i + 1 := by omega
    rw [dite_eq_left h2, dite_eq_left h1]
    have hcast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = (⟨(j : ℕ), h1⟩ : Fin i).castSucc := by
      ext; simp
    rw [hcast, tEvalLastHom_X_castSucc]
  · by_cases h2 : (j : ℕ) < i + 1
    · rw [dite_eq_left h2, dite_eq_right h1]
      have hlast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = Fin.last i := by
        ext; simp; omega
      rw [hlast, tEvalLastHom_X_last]
    · rw [dite_eq_right h2, dite_eq_right h1, map_zero]

/-- Vanishing of cohomology in the partial tower complex `C_{k+1}^i` below `B_{k+1} - p^{k+1}(N_k - i)`. -/
lemma tCohomVanishes_partialTau {K : Type*} [Field K] {m p k : ℕ} [CharP K p]
    (hp : p.Prime) {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (hli : LinearIndependent K u)
    (i : ℕ) (hi : i ≤ N (Fin.last k)) :
    ∀ h : ℤ,
      h < Bk p k (layerSpace hN u) - (p ^ (k + 1) : ℤ) * ((N (Fin.last k) - i : ℕ) : ℤ) →
      TCohomVanishes p k
        (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K i)) h := by
  let n_top := N (Fin.last k)
  have hC := (tower_first_weight hp k n_top hN rfl u hli).1
  let e_split : Fin n_top ≃ Fin ((n_top - i) + i) :=
    { toFun := fun j =>
        if h : (j : ℕ) < i then ⟨(n_top - i) + (j : ℕ), by omega⟩
        else ⟨(j : ℕ) - i, by omega⟩
      invFun := fun r =>
        if h : (r : ℕ) < n_top - i then ⟨i + (r : ℕ), by omega⟩
        else ⟨(r : ℕ) - (n_top - i), by omega⟩
      left_inv := fun j => by
        ext
        by_cases h : (j : ℕ) < i
        · simp only [dite_eq_left h]
          have hge : ¬ (n_top - i) + (j : ℕ) < n_top - i := by omega
          simp only [dite_eq_right hge]; omega
        · simp only [dite_eq_right h]
          have hlt : (j : ℕ) - i < n_top - i := by omega
          simp only [dite_eq_left hlt]; omega
      right_inv := fun r => by
        ext
        by_cases h : (r : ℕ) < n_top - i
        · simp only [dite_eq_left h]
          have hge : ¬ i + (r : ℕ) < i := by omega
          simp only [dite_eq_right hge]; omega
        · simp only [dite_eq_right h]
          have hlt : (r : ℕ) - (n_top - i) < i := by omega
          simp only [dite_eq_left hlt]; omega }
  let e := renameRingEquiv K e_split
  have hC' : ∀ h' < Bk p k (layerSpace hN u),
      TCohomVanishes p k
        (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (fun j => e (MvPolynomial.X j))) h' := by
    intro h' hh'
    have h1 := (tCohomVanishes_mapTower_equiv_iff e hN (p := p) (k := k)
      (u := fun j a => MvPolynomial.C (u j a)) (τ := MvPolynomial.X) (h := h')).mpr (hC h' hh')
    have hu : (fun j a => e (MvPolynomial.C (u j a))) = fun j a => MvPolynomial.C (u j a) := by
      ext j a; simp [e]
    simpa only [hu] using h1
  have hdrop := tower_evalDropHom_vanishing hN hp u (n_top - i) i (fun j => e (MvPolynomial.X j))
    (Bk p k (layerSpace hN u)) hC'
  have hτ_eq : (fun j => evalDropHom K (n_top - i) i (e (MvPolynomial.X j))) = tPartialTau K i := by
    funext j
    simp only [e, renameRingEquiv_X, evalDropHom_X, tPartialTau]
    by_cases hj : (j : ℕ) < i
    · have hej : (e_split j : ℕ) = (n_top - i) + (j : ℕ) := by simp [e_split, dite_eq_left hj]
      have hge : ¬ (e_split j : ℕ) < n_top - i := by omega
      rw [dite_eq_right hge, dite_eq_left hj]
      congr 1; ext; simp [hej]
    · have hej : (e_split j : ℕ) = (j : ℕ) - i := by simp [e_split, dite_eq_right hj]
      have hlt : (e_split j : ℕ) < n_top - i := by omega
      rw [dite_eq_left hlt, dite_eq_right hj]
  rwa [hτ_eq] at hdrop

end PartialComplex

section TowerProducts

/-! ### Tower divided-power products `layerProd` and `towerProd` -/

/-- Natural-number weighted dimension sum `D_k = ∑_{j=0}^k (p^{j+1} - p^j) N_j`. -/
def D_prefixNat (p k : ℕ) (N : Fin (k + 1) → ℕ) : ℕ :=
  ∑ j : Fin (k + 1), (p ^ ((j : ℕ) + 1) - p ^ (j : ℕ)) * N j

lemma D_prefixNat_cast {p k : ℕ} (hp : 1 ≤ p) (N : Fin (k + 1) → ℕ) :
    (D_prefixNat p k N : ℤ) = D_prefix p k N := by
  unfold D_prefixNat D_prefix
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hle : p ^ (j : ℕ) ≤ p ^ ((j : ℕ) + 1) := Nat.pow_le_pow_right hp (Nat.le_succ _)
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

/-- Layer-`j` factor `∏_{i < N j} (u_i^{[p^j]})^{p - 1}` in `SqZeroAlg K m`. -/
def layerProd {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ) {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (j : Fin (k + 1)) : SqZeroAlg K m :=
  ∏ i : Fin (N j), (divPow (layerPrefix hN u j i) (p ^ (j : ℕ))) ^ (p - 1)

/-- Full tower product `P_{k+1} = ∏_{j=0}^k layerProd p hN u j` in `SqZeroAlg K m`. -/
def towerProd {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ) {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K) : SqZeroAlg K m :=
  ∏ j : Fin (k + 1), layerProd p hN u j

lemma layerProd_isHomog {K : Type*} [CommRing K] {m k : ℕ} {p : ℕ} (_hp : 1 ≤ p)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (j : Fin (k + 1)) :
    (layerProd p hN u j).IsHomog ((p ^ ((j : ℕ) + 1) - p ^ (j : ℕ)) * N j) := by
  unfold layerProd
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin (N j))),
      ((divPow (layerPrefix hN u j i) (p ^ (j : ℕ))) ^ (p - 1)).IsHomog
        (p ^ ((j : ℕ) + 1) - p ^ (j : ℕ)) := by
    intro i _
    have hpow := (divPow_isHomog (layerPrefix hN u j i) (p ^ (j : ℕ))).pow (p - 1)
    have heq : (p - 1) * p ^ (j : ℕ) = p ^ ((j : ℕ) + 1) - p ^ (j : ℕ) := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rwa [heq] at hpow
  have hprod := SqZeroAlg.IsHomog.prod Finset.univ
    (fun _ : Fin (N j) => p ^ ((j : ℕ) + 1) - p ^ (j : ℕ))
    (fun i : Fin (N j) => (divPow (layerPrefix hN u j i) (p ^ (j : ℕ))) ^ (p - 1)) hdeg
  simpa [mul_comm] using hprod

lemma towerProd_isHomog {K : Type*} [CommRing K] {m k : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K) :
    (towerProd p hN u).IsHomog (D_prefixNat p k N) := by
  unfold towerProd D_prefixNat
  exact SqZeroAlg.IsHomog.prod (Finset.univ : Finset (Fin (k + 1)))
    (fun j : Fin (k + 1) => (p ^ ((j : ℕ) + 1) - p ^ (j : ℕ)) * N j)
    (fun j : Fin (k + 1) => layerProd p hN u j)
    fun j _ => layerProd_isHomog hp hN u j

lemma towerProd_succ {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ)
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next)
    (u : Fin (N_next 0) → Fin m → K) :
    let hN_prev : Antitone (fun j : Fin (k + 1) => N_next j.castSucc) :=
      fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h)
    towerProd p hN_next u =
      towerProd p hN_prev (restrictFirst u) * layerProd p hN_next u (Fin.last (k + 1)) := by
  intro hN_prev
  unfold towerProd
  rw [Fin.prod_univ_castSucc]
  congr 1

/-- Up to a unit sign `∏ i, (-1)^{lvl i}`, `∏ i, u_i^{[p^{lvl i} - 1]}` equals `towerProd p hN u`. -/
lemma towerProd_eq_divPow_prod {K : Type*} [CommRing K] {m k : ℕ} {p : ℕ}
    [CharP K p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K)
    (lvl : Fin (N 0) → ℕ) (hlvl_le : ∀ i : Fin (N 0), lvl i ≤ k + 1)
    (hcut : ∀ (j : Fin (k + 1)) (i : Fin (N 0)), (i : ℕ) < N j ↔ (j : ℕ) < lvl i) :
    (∏ i : Fin (N 0), (-1 : K) ^ lvl i) • (∏ i : Fin (N 0), divPow (u i) (p ^ lvl i - 1)) =
      towerProd p hN u := by
  let S_pair : Finset (Fin (k + 1) × Fin (N 0)) :=
    Finset.univ.filter fun q => (q.2 : ℕ) < N q.1
  let f : Fin (k + 1) × Fin (N 0) → SqZeroAlg K m :=
    fun q => (divPow (u q.2) (p ^ (q.1 : ℕ))) ^ (p - 1)
  have hL_prod : towerProd p hN u = ∏ q ∈ S_pair, f q := by
    unfold towerProd layerProd
    calc
      (∏ j : Fin (k + 1), ∏ i : Fin (N j),
          (divPow (layerPrefix hN u j i) (p ^ (j : ℕ))) ^ (p - 1)) =
          ∏ q ∈ Finset.univ.sigma (fun j : Fin (k + 1) => (Finset.univ : Finset (Fin (N j)))),
            (divPow (layerPrefix hN u q.1 q.2) (p ^ (q.1 : ℕ))) ^ (p - 1) :=
        Finset.prod_sigma' Finset.univ (fun j : Fin (k + 1) => (Finset.univ : Finset (Fin (N j))))
          (fun j i => (divPow (layerPrefix hN u j i) (p ^ (j : ℕ))) ^ (p - 1))
      _ = ∏ q ∈ S_pair, f q :=
        Finset.prod_bij
          (fun (q : Σ j : Fin (k + 1), Fin (N j)) _ =>
            (q.1, ⟨q.2.1, Nat.lt_of_lt_of_le q.2.2 (hN (Fin.zero_le q.1))⟩))
          (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.2⟩)
          (fun ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h => by
            have hj : j₁ = j₂ := congrArg Prod.fst h
            subst hj
            have hi : (i₁ : ℕ) = (i₂ : ℕ) := congrArg (fun p => (p.2 : ℕ)) h
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
          (fun ⟨j, i⟩ hmem => by
            have hi : (i : ℕ) < N j := (Finset.mem_filter.mp hmem).2
            exact ⟨⟨j, ⟨i.1, hi⟩⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext rfl)⟩)
          (fun _ _ => rfl)
  have hR_prod : (∏ i : Fin (N 0), ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < lvl i),
      (divPow (u i) (p ^ (j : ℕ))) ^ (p - 1)) = ∏ q ∈ S_pair, f q := by
    symm
    calc
      (∏ q ∈ S_pair, f q) =
          ∏ q ∈ Finset.univ.sigma (fun i : Fin (N 0) =>
            Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < lvl i)),
            (divPow (u q.1) (p ^ (q.2 : ℕ))) ^ (p - 1) :=
        Finset.prod_bij
          (fun (q : Fin (k + 1) × Fin (N 0)) _ => (⟨q.2, q.1⟩ : Σ _ : Fin (N 0), Fin (k + 1)))
          (fun q hq => by
            simp only [S_pair, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut q.1 q.2).mp hq⟩⟩)
          (fun ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h => by
            have hi : i₁ = i₂ := congrArg Sigma.fst h
            subst hi
            have hj : j₁ = j₂ := eq_of_heq (Sigma.ext_iff.mp h).2
            subst hj; rfl)
          (fun ⟨i, j⟩ hmem => by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
            exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut j i).mpr hmem⟩, rfl⟩)
          (fun _ _ => rfl)
      _ = ∏ i : Fin (N 0), ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < lvl i),
            (divPow (u i) (p ^ (j : ℕ))) ^ (p - 1) :=
        (Finset.prod_sigma' Finset.univ
          (fun i : Fin (N 0) => Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < lvl i))
          (fun i j => (divPow (u i) (p ^ (j : ℕ))) ^ (p - 1))).symm
  have hscalar :
      (∏ i : Fin (N 0), (-1 : K) ^ lvl i) • (∏ i : Fin (N 0), divPow (u i) (p ^ lvl i - 1)) =
      ∏ i : Fin (N 0), ((-1 : K) ^ lvl i) • divPow (u i) (p ^ lvl i - 1) := by
    clear hL_prod hR_prod
    induction (Finset.univ : Finset (Fin (N 0))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
      simp only [← smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm ((-1 : K) ^ lvl a)]
  rw [hscalar, hL_prod, ← hR_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [divPow_prime_pow_sub_one_eq_prod hp (u i) (lvl i), smul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]
  refine Finset.prod_bij (fun a ha => (⟨a, Nat.lt_of_lt_of_le (Finset.mem_range.mp ha) (hlvl_le i)⟩ : Fin (k + 1)))
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j hj => ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
    (fun _ _ => rfl)

end TowerProducts

section ExplicitReps

/-! ### Explicit representatives `w_i` in `C_{k+1}^i` and connecting step identity -/

/-- Tail subset `{j : Fin n | i ≤ j}` of the top exterior layer. -/
def tTailSet (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => i ≤ (j : ℕ)

/-- Embedding of top-layer indices `Fin (N (Fin.last k))` into `LayerIdx (k + 1) N`. -/
def topLayerEmb {k : ℕ} {N : Fin (k + 1) → ℕ} : Fin (N (Fin.last k)) ↪ LayerIdx (k + 1) N where
  toFun j := ⟨Fin.last k, j⟩
  inj' a b h := by cases h; rfl

@[simp] lemma topLayerEmb_apply {k : ℕ} {N : Fin (k + 1) → ℕ} (j : Fin (N (Fin.last k))) :
    topLayerEmb (k := k) (N := N) j = ⟨Fin.last k, j⟩ := rfl

/-- Embedded top-layer exterior subset `tTopTail i ⊆ LayerIdx (k + 1) N`. -/
def tTopTail {k : ℕ} {N : Fin (k + 1) → ℕ} (i : ℕ) : Finset (LayerIdx (k + 1) N) :=
  (tTailSet (N (Fin.last k)) i).map topLayerEmb

lemma tTopTail_card {k : ℕ} {N : Fin (k + 1) → ℕ} {i : ℕ} (hi : i ≤ N (Fin.last k)) :
    (tTopTail (k := k) (N := N) i).card = N (Fin.last k) - i := by
  unfold tTopTail tTailSet
  rw [Finset.card_map]
  have hbij : (Finset.univ.filter fun j : Fin (N (Fin.last k)) => i ≤ (j : ℕ)).card =
      (Finset.univ : Finset (Fin (N (Fin.last k) - i))).card := by
    refine Finset.card_bij (fun j hj =>
      (⟨(j : ℕ) - i, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N (Fin.last k) - i)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : (a : ℕ) - i = (b : ℕ) - i := congrArg Fin.val hab
        ext; omega)
      (fun b _ => ⟨⟨i + (b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        by ext; simp⟩)
    --
  simpa using hbij

/-- Prefix product `f * ∏_{j < i} (u_{last, j}^{[p^k]})^{p - 1}` in `SqZeroAlg K m`. -/
def tTopPrefixProd {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ) {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (f : SqZeroAlg K m) (i : ℕ) : SqZeroAlg K m :=
  f * ∏ j ∈ Finset.univ.filter (fun j : Fin (N (Fin.last k)) => (j : ℕ) < i),
    (divPow (layerPrefix hN u (Fin.last k) j) (p ^ k)) ^ (p - 1)

lemma tTopPrefixProd_zero {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ) {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (f : SqZeroAlg K m) :
    tTopPrefixProd p hN u f 0 = f := by
  unfold tTopPrefixProd
  have hempty : (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < 0) = ∅ := by
    ext j; simp
  rw [hempty, Finset.prod_empty, mul_one]

lemma tTopPrefixProd_full {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ) {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (f : SqZeroAlg K m) :
    tTopPrefixProd p hN u f (N (Fin.last k)) = f * layerProd p hN u (Fin.last k) := by
  unfold tTopPrefixProd layerProd
  have huniv : (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < N (Fin.last k)) =
      Finset.univ := by
    ext j; simp
  rw [huniv]
  simp [Fin.val_last]

lemma tTopPrefixProd_succ {K : Type*} [CommRing K] {m k : ℕ} (p : ℕ) {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (f : SqZeroAlg K m)
    {i : ℕ} (hi : i < N (Fin.last k)) :
    tTopPrefixProd p hN u f (i + 1) =
      (divPow (layerPrefix hN u (Fin.last k) ⟨i, hi⟩) (p ^ k)) ^ (p - 1) *
        tTopPrefixProd p hN u f i := by
  unfold tTopPrefixProd
  have hset : (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < i + 1) =
      insert (⟨i, hi⟩ : Fin (N (Fin.last k)))
        (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin (N (Fin.last k))) ∉
      Finset.univ.filter (fun j : Fin (N (Fin.last k)) => (j : ℕ) < i) := by
    simp
  rw [hset, Finset.prod_insert hnot]
  ring

lemma tTopPrefixProd_isHomog {K : Type*} [CommRing K] {m k d₀ : ℕ} {p : ℕ} (_hp : 1 ≤ p)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K)
    {f : SqZeroAlg K m} (hf : f.IsHomog d₀) {i : ℕ} (hi : i ≤ N (Fin.last k)) :
    (tTopPrefixProd p hN u f i).IsHomog (d₀ + i * (p ^ (k + 1) - p ^ k)) := by
  unfold tTopPrefixProd
  have hcard : (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < i).card = i := by
    have hbij : (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < i).card =
        (Finset.univ : Finset (Fin i)).card := by
      refine Finset.card_bij (fun j hj => (⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩ : Fin i))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (congrArg (fun x : Fin i => (x : ℕ)) hab))
        (fun b _ => ⟨⟨(b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by ext; simp⟩)
    simpa using hbij
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin (N (Fin.last k)) => (j : ℕ) < i),
      (divPow (layerPrefix hN u (Fin.last k) j) (p ^ k)) ^ (p - 1)).IsHomog (i * (p ^ (k + 1) - p ^ k)) := by
    have h1 := SqZeroAlg.IsHomog.prod
      (Finset.univ.filter fun j : Fin (N (Fin.last k)) => (j : ℕ) < i)
      (fun _ => p ^ (k + 1) - p ^ k)
      (fun j => (divPow (layerPrefix hN u (Fin.last k) j) (p ^ k)) ^ (p - 1))
      fun j _ => by
        have hp' := (divPow_isHomog (layerPrefix hN u (Fin.last k) j) (p ^ k)).pow (p - 1)
        have heq : (p - 1) * p ^ k = p ^ (k + 1) - p ^ k := by
          rw [Nat.sub_mul, one_mul, pow_succ']
        rwa [heq] at hp'
    simpa [hcard] using h1
  exact hf.mul hprod

/-- Tower module element supported at a single exterior subset `I₀` with algebraic part `a`. -/
def tConstElem {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : SqZeroAlg R m) (I₀ : Finset (LayerIdx (k + 1) N)) : TowerMod R m (k + 1) N :=
  fun q => if q.2 = I₀ then a.coeff q.1 else 0

lemma tConstElem_isTWeight {R : Type*} [CommRing R] {m k d : ℕ} (p : ℕ)
    {N : Fin (k + 1) → ℕ} {a : SqZeroAlg R m} (ha : a.IsHomog d) {i : ℕ} (hi : i ≤ N (Fin.last k)) :
    IsTWeight p k
      (2 * (d : ℤ) + ((N (Fin.last k) - i : ℕ) : ℤ) * ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)))
      (tConstElem a (tTopTail (k := k) (N := N) i)) := by
  intro S I hne
  by_contra h0
  simp only [tConstElem, ite_eq_right_iff, not_forall] at h0
  rcases h0 with ⟨rfl, hcoeff⟩
  have hS : S.card = d := by
    by_contra hSd
    exact hcoeff (ha S hSd)
  have hsum : ∑ e ∈ tTopTail (k := k) (N := N) i,
      ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) =
      ((N (Fin.last k) - i : ℕ) : ℤ) * ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) := by
    unfold tTopTail
    rw [Finset.sum_map]
    simp only [topLayerEmb_apply, Fin.val_last]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (tTailSet (N (Fin.last k)) i).card = N (Fin.last k) - i := by
      have hc := tTopTail_card (k := k) (N := N) hi
      unfold tTopTail at hc
      rwa [Finset.card_map] at hc
    rw [hcard]
  apply hne
  unfold towerWeight
  rw [hS, hsum]

lemma mapTower_tEvalLastHom_tConstElem {K : Type*} [CommRing K] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (i : ℕ) (a : SqZeroAlg K m) (I₀ : Finset (LayerIdx (k + 1) N)) :
    TowerMod.mapTower (tEvalLastHom K i)
        (tConstElem (N := N) (SqZeroAlg.map MvPolynomial.C a) I₀) =
      tConstElem (N := N) (SqZeroAlg.map MvPolynomial.C a) I₀ := by
  ext ⟨S, J⟩
  simp only [TowerMod.mapTower_apply, tConstElem]
  split_ifs <;> simp

lemma mulA_tConstElem {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (b a : SqZeroAlg R m) (I₀ : Finset (LayerIdx (k + 1) N)) :
    TowerMod.mulA b (tConstElem (N := N) a I₀) = tConstElem (N := N) (b * a) I₀ := by
  ext ⟨S, J⟩
  simp only [TowerMod.mulA_apply, tConstElem, SqZeroAlg.mul_coeff]
  split_ifs with hJI
  · rfl
  · simp

lemma eps_tConstElem_of_mem {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : SqZeroAlg R m) {I₀ : Finset (LayerIdx (k + 1) N)} {e : LayerIdx (k + 1) N} (he : e ∈ I₀) :
    TowerMod.eps e (tConstElem a I₀) = 0 := by
  ext ⟨S, J⟩
  simp only [TowerMod.eps_apply, tConstElem, Pi.zero_apply]
  split_ifs with heJ hJI
  · exfalso
    have hnot : e ∉ J.erase e := Finset.notMem_erase e J
    rw [hJI] at hnot
    exact hnot he
  · simp
  · rfl

lemma iota_tConstElem_of_notMem {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : SqZeroAlg R m) {I₀ : Finset (LayerIdx (k + 1) N)} {e : LayerIdx (k + 1) N} (he : e ∉ I₀) :
    TowerMod.iota e (tConstElem a I₀) = 0 := by
  ext ⟨S, J⟩
  simp only [TowerMod.iota_apply, tConstElem, Pi.zero_apply]
  by_cases heJ : e ∉ J
  · rw [ite_eq_left heJ]
    have hne : insert e J ≠ I₀ := fun heq => he (heq ▸ Finset.mem_insert_self e J)
    rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right heJ]

lemma iota_tConstElem_tTopTail {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : SqZeroAlg R m) {i : ℕ} (hi : i < N (Fin.last k)) :
    TowerMod.iota (⟨Fin.last k, ⟨i, hi⟩⟩ : LayerIdx (k + 1) N) (tConstElem a (tTopTail i)) =
      tConstElem a (tTopTail (i + 1)) := by
  ext ⟨S, J⟩
  let e₀ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨i, hi⟩⟩
  simp only [TowerMod.iota_apply, tConstElem]
  have hins : insert e₀ (tTopTail (i + 1)) = tTopTail i := by
    ext ⟨r, x⟩
    simp only [Finset.mem_insert, tTopTail, tTailSet, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨y, hy, hEq⟩)
      · exact ⟨⟨i, hi⟩, le_rfl, h.symm⟩
      · simp only [topLayerEmb_apply] at hEq
        cases hEq
        exact ⟨y, Nat.le_of_succ_le hy, rfl⟩
    · rintro ⟨y, hy, hEq⟩
      simp only [topLayerEmb_apply] at hEq
      cases hEq
      rcases Nat.eq_or_lt_of_le hy with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨y, hlt, rfl⟩
  have hnot_mem : e₀ ∉ tTopTail (i + 1) := by
    simp only [tTopTail, tTailSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, topLayerEmb_apply, not_exists, not_and]
    intro y hy hEq
    have hv := congrArg (fun q : LayerIdx (k + 1) N => (q.2 : ℕ)) hEq
    simp only [e₀] at hv
    omega
  by_cases hJ : J = tTopTail (i + 1)
  · subst hJ
    rw [ite_eq_left hnot_mem, ite_eq_left hins, ite_eq_left rfl]
    have hfilt : ((tTopTail (i + 1)).filter (· < e₀)) = ∅ := by
      ext ⟨r, x⟩
      simp only [Finset.mem_filter, tTopTail, tTailSet, Finset.mem_map, Finset.mem_univ,
        true_and, topLayerEmb_apply, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨y, hy, hEq⟩ hlt
      cases hEq
      rw [layerIdx_lt_iff] at hlt
      rcases hlt with h1 | ⟨_, h2⟩
      · exact absurd h1 (lt_irrefl _)
      · have h2' : (y : ℕ) < i := h2
        omega
    have hsign : TowerMod.extSign e₀ (tTopTail (i + 1)) = 1 := by
      unfold TowerMod.extSign
      rw [hfilt, Finset.card_empty, pow_zero]
    rw [hsign, Int.cast_one, one_mul]
  · rw [ite_eq_right hJ]
    by_cases heJ : e₀ ∉ J
    · rw [ite_eq_left heJ]
      have hne : insert e₀ J ≠ tTopTail i := by
        intro heq
        apply hJ
        have h1 := congrArg (fun T : Finset (LayerIdx (k + 1) N) => T.erase e₀) heq
        rw [Finset.erase_insert heJ, ← hins, Finset.erase_insert hnot_mem] at h1
        exact h1
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right heJ]

lemma towerDiff_tConstElem_step {K : Type*} [CommRing K] {m p k : ℕ} [CharP K p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (f : SqZeroAlg K m)
    (hf_ann : ∀ e : LayerIdx (k + 1) N, e.1 ≠ Fin.last k →
      f * divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)) = 0)
    {i : ℕ} (hi : i < N (Fin.last k)) :
    towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K (i + 1))
      (tConstElem (SqZeroAlg.map MvPolynomial.C (tTopPrefixProd p hN u f i)) (tTopTail i)) =
    (MvPolynomial.X (Fin.last i) : MvPolynomial (Fin (i + 1)) K) •
      tConstElem (SqZeroAlg.map MvPolynomial.C (tTopPrefixProd p hN u f (i + 1))) (tTopTail (i + 1)) := by
  rw [towerDiff_apply]
  let prefix_i := tTopPrefixProd p hN u f i
  have heps_zero : ∀ e : LayerIdx (k + 1) N,
      TowerMod.mulA
        (divPow (fun a => (MvPolynomial.C (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ a) :
          MvPolynomial (Fin (i + 1)) K)) (p ^ (e.1 : ℕ)))
        (TowerMod.eps e (tConstElem (SqZeroAlg.map MvPolynomial.C prefix_i) (tTopTail i))) = 0 := by
    intro ⟨r, j⟩
    let v_e : Fin m → K := u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩
    have hv_e : (fun a => (MvPolynomial.C (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ a) :
        MvPolynomial (Fin (i + 1)) K)) =
        fun a => (MvPolynomial.C (v_e a) : MvPolynomial (Fin (i + 1)) K) := rfl
    by_cases hr : r = Fin.last k
    · subst hr
      by_cases hji : (j : ℕ) < i
      · rw [← TowerMod.eps_mulA, hv_e, ← map_divPow MvPolynomial.C v_e (p ^ (Fin.last k : ℕ)),
          mulA_tConstElem, ← map_mul]
        have hmul0 : divPow v_e (p ^ k) * prefix_i = 0 := by
          unfold prefix_i tTopPrefixProd
          have hjmem : j ∈ Finset.univ.filter (fun j' : Fin (N (Fin.last k)) => (j' : ℕ) < i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
          have hve_eq : layerPrefix hN u (Fin.last k) j = v_e := rfl
          rw [← mul_assoc, mul_comm (divPow v_e (p ^ k)) f, mul_assoc,
            ← Finset.mul_prod_erase _ _ hjmem, ← mul_assoc, hve_eq]
          have hpow0 : divPow v_e (p ^ k) * (divPow v_e (p ^ k)) ^ (p - 1) = 0 := by
            rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
            exact divPow_pow_char_eq_zero hp v_e (Nat.one_le_pow _ _ hp.pos)
          rw [mul_assoc f, ← mul_assoc (divPow v_e (p ^ k)), hpow0, zero_mul, mul_zero]
        simp only [Fin.val_last] at hmul0 ⊢
        rw [hmul0, map_zero]
        ext ⟨S, J⟩; simp [tConstElem]
      · have hmem : (⟨Fin.last k, j⟩ : LayerIdx (k + 1) N) ∈ tTopTail i := by
          simp only [tTopTail, tTailSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, topLayerEmb_apply]
          exact ⟨j, by omega, rfl⟩
        rw [eps_tConstElem_of_mem _ hmem, TowerMod.mulA_zero_right]
    · rw [← TowerMod.eps_mulA, hv_e, ← map_divPow MvPolynomial.C v_e (p ^ (r : ℕ)),
        mulA_tConstElem, ← map_mul]
      have hmul0 : divPow v_e (p ^ (r : ℕ)) * prefix_i = 0 := by
        unfold prefix_i tTopPrefixProd
        rw [← mul_assoc, mul_comm (divPow v_e (p ^ (r : ℕ))) f,
          hf_ann ⟨r, j⟩ hr, zero_mul]
      rw [hmul0, map_zero]
      ext ⟨S, J⟩; simp [tConstElem]
  rw [Finset.sum_eq_zero (fun e _ => heps_zero e), zero_add]
  have hiota_only : ∀ j : Fin (N (Fin.last k)), j ≠ ⟨i, hi⟩ →
      tPartialTau K (i + 1) j • TowerMod.mulA
        ((divPow (fun a => (MvPolynomial.C
          (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le (Fin.last k)))⟩ a) :
          MvPolynomial (Fin (i + 1)) K)) (p ^ k)) ^ (p - 1))
        (TowerMod.iota ⟨Fin.last k, j⟩
          (tConstElem (SqZeroAlg.map MvPolynomial.C (tTopPrefixProd p hN u f i)) (tTopTail i))) = 0 := by
    intro j hj
    have hval : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    by_cases hji : (j : ℕ) < i
    · have hnot : (⟨Fin.last k, j⟩ : LayerIdx (k + 1) N) ∉ tTopTail i := by
        simp only [tTopTail, tTailSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, topLayerEmb_apply, not_exists, not_and]
        intro y hy hEq
        have hv := congrArg (fun q : LayerIdx (k + 1) N => (q.2 : ℕ)) hEq
        simp only at hv
        omega
      rw [iota_tConstElem_of_notMem _ hnot, TowerMod.mulA_zero_right, smul_zero]
    · have hτ0 : tPartialTau K (i + 1) j = 0 := by
        unfold tPartialTau
        rw [dite_eq_right (by omega)]
      rw [hτ0, zero_smul]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (N (Fin.last k)))
    (fun j _ hj => hiota_only j hj)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hτi : tPartialTau K (i + 1) (⟨i, hi⟩ : Fin (N (Fin.last k))) = MvPolynomial.X (Fin.last i) := by
    unfold tPartialTau
    rw [dite_eq_left (by simp)]
    rfl
  rw [hτi]
  congr 1
  rw [iota_tConstElem_tTopTail _ hi]
  have hpow_map :
      (divPow (fun a => (MvPolynomial.C (u ⟨i, Nat.lt_of_lt_of_le hi (hN (Fin.zero_le (Fin.last k)))⟩ a) :
        MvPolynomial (Fin (i + 1)) K)) (p ^ k)) ^ (p - 1) =
      SqZeroAlg.map MvPolynomial.C
        ((divPow (layerPrefix hN u (Fin.last k) ⟨i, hi⟩) (p ^ k)) ^ (p - 1)) := by
    rw [← map_divPow MvPolynomial.C _ (p ^ k)]
    change (SqZeroAlg.map MvPolynomial.C (divPow (layerPrefix hN u (Fin.last k) ⟨i, hi⟩) (p ^ k))) ^ (p - 1) = _
    rw [← map_pow]
  rw [hpow_map, mulA_tConstElem, ← map_mul, ← tTopPrefixProd_succ p hN u f hi]

lemma tower_lift_constElem_not_boundary {K : Type*} [Field K] {m p k d₀ : ℕ} [CharP K p]
    (hp : p.Prime) {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (hli : LinearIndependent K u)
    (f : SqZeroAlg K m) (hf : f.IsHomog d₀)
    (hf_ann : ∀ e : LayerIdx (k + 1) N, e.1 ≠ Fin.last k →
      f * divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)) = 0)
    (hBk : 2 * (d₀ : ℤ) + 2 * ((p ^ (k + 1) : ℤ) - (p ^ k : ℤ)) * (N (Fin.last k) : ℤ) -
      (p ^ (k + 1) : ℤ) < Bk p k (layerSpace hN u))
    (hbase : ¬ IsTBoundary p k
      (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K 0))
      (2 * (d₀ : ℤ) + ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) * (N (Fin.last k) : ℤ))
      (tConstElem (SqZeroAlg.map MvPolynomial.C f) (tTopTail 0))) :
    tTopPrefixProd p hN u f (N (Fin.last k)) ≠ 0 := by
  let n_top := N (Fin.last k)
  let h : ℕ → ℤ := fun i =>
    2 * (d₀ : ℤ) + ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) * (n_top : ℤ) + (p ^ (k + 1) : ℤ) * (i : ℤ)
  have hstep : ∀ i ≤ n_top,
      ¬ IsTBoundary p k
        (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K i))
        (h i)
        (tConstElem (SqZeroAlg.map MvPolynomial.C (tTopPrefixProd p hN u f i)) (tTopTail i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [tTopPrefixProd_zero]
      simpa [h, n_top] using hbase
    | succ i ih =>
      intro hi1
      have hi : i < n_top := hi1
      have hnot_i := ih (Nat.le_of_lt hi)
      have hcomm : ∀ x, TowerMod.mapTower (tEvalLastHom K i)
          (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K (i + 1)) x) =
          towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K i)
            (TowerMod.mapTower (tEvalLastHom K i) x) := by
        intro x
        have h1 := mapTower_towerDiff (tEvalLastHom K i) hN (p := p) (k := k)
          (fun j a => MvPolynomial.C (u j a)) (tPartialTau K (i + 1)) x
        simp only [tEvalLastHom_C, tEvalLastHom_tPartialTau] at h1
        exact h1
      have hvan : TCohomVanishes p k
          (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K (i + 1))) (h i) := by
        apply tCohomVanishes_partialTau hp hN u hli (i + 1) hi1
        have hsubZ : ((n_top - (i + 1) : ℕ) : ℤ) = (n_top : ℤ) - ((i : ℤ) + 1) := by
          rw [Nat.cast_sub hi1]; push_cast; ring
        change h i < Bk p k (layerSpace hN u) - (p ^ (k + 1) : ℤ) * ((n_top - (i + 1) : ℕ) : ℤ)
        rw [hsubZ]
        dsimp only [h, n_top] at hBk ⊢
        linarith
      have hz_wt : IsTWeight p k (h i)
          (tConstElem (N := N) (SqZeroAlg.map (MvPolynomial.C : K →+* MvPolynomial (Fin (i + 1)) K)
            (tTopPrefixProd p hN u f i)) (tTopTail i)) := by
        have hhom := tTopPrefixProd_isHomog hp.one_le hN u hf (Nat.le_of_lt hi)
        have hhom_map : (SqZeroAlg.map (MvPolynomial.C : K →+* MvPolynomial (Fin (i + 1)) K)
            (tTopPrefixProd p hN u f i)).IsHomog (d₀ + i * (p ^ (k + 1) - p ^ k)) := by
          intro S hS
          simp only [SqZeroAlg.map_coeff]
          rw [hhom S hS, map_zero]
        have hw := tConstElem_isTWeight (N := N) p hhom_map (Nat.le_of_lt hi)
        have hle : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.one_le (Nat.le_succ k)
        have heq : 2 * ((d₀ + i * (p ^ (k + 1) - p ^ k) : ℕ) : ℤ) +
            ((N (Fin.last k) - i : ℕ) : ℤ) * ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) = h i := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub (Nat.le_of_lt hi)]
          dsimp only [h, n_top]
          push_cast
          ring
        rwa [heq] at hw
      have hDz := towerDiff_tConstElem_step hp hN u f hf_ann hi
      have hnot_map : ¬ IsTBoundary p k
          (towerDiff p k hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K i)) (h i)
          (TowerMod.mapTower (tEvalLastHom K i)
            (tConstElem (SqZeroAlg.map MvPolynomial.C (tTopPrefixProd p hN u f i)) (tTopTail i))) := by
        rwa [mapTower_tEvalLastHom_tConstElem]
      have hnext := tower_cut_connecting_inj (tEvalLastHom K i) (MvPolynomial.X (Fin.last i))
        (tEvalLastHom_X_last K i) _ _ hcomm hvan hz_wt hDz hnot_map
      have hhi : h i + (p ^ (k + 1) : ℤ) = h (i + 1) := by
        dsimp only [h]; push_cast; ring
      rwa [hhi] at hnext
  have hwn_nb := hstep n_top le_rfl
  intro hprod0
  apply hwn_nb
  change tTopPrefixProd p hN u f n_top = 0 at hprod0
  rw [hprod0]
  have hconst0 : tConstElem (N := N)
      (SqZeroAlg.map (MvPolynomial.C : K →+* MvPolynomial (Fin n_top) K) (0 : SqZeroAlg K m))
      (tTopTail n_top) = 0 := by
    ext ⟨S, J⟩
    simp [tConstElem]
  rw [hconst0]
  exact IsTBoundary.zero

end ExplicitReps

section Theorem4AndConsequences

/-! ### Theorem 4 (`tower_prod_ne_zero`, `tower_prod_divPow_ne_zero`), Corollary 5, and Section 7.1 -/

/-- **Theorem 4 (`thm:nonvanishing`):**
    If every strict prefix satisfies `B_r = 2 D_{r-1}` (`1 ≤ r ≤ k`) and
    `B_{k+1} > 2 D_k - p^{k+1}`, then `towerProd p hN u ≠ 0` in `A`.
    Works uniformly for all primes `p` (including `p = 2`). -/
theorem tower_prod_ne_zero {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) {K : Type*} [Field K] [CharP K p] {m : ℕ}
      {N : Fin (k + 1) → ℕ} (hN : Antitone N)
      (u : Fin (N 0) → Fin m → K), LinearIndependent K u →
      (∀ r : Fin k,
        let N_r : Fin (r.1 + 1) → ℕ := fun j => N ⟨j.1, by omega⟩
        let hN_r : Antitone N_r := fun _ _ h => hN (Fin.mk_le_mk.mpr h)
        Bk p r.1 (layerSpace hN_r (fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le _))⟩)) =
          2 * D_prefix p r.1 N_r) →
      2 * D_prefix p k N - (p ^ (k + 1) : ℤ) < Bk p k (layerSpace hN u) →
      towerProd p hN u ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro K _ _ m N hN u hli _ hBk
    have hfull := tTopPrefixProd_full p hN u (1 : SqZeroAlg K m)
    rw [one_mul] at hfull
    have hprod_eq : towerProd p hN u = tTopPrefixProd p hN u 1 (N (Fin.last 0)) := by
      rw [hfull]; unfold towerProd; rw [Fin.prod_univ_one]; rfl
    rw [hprod_eq]
    refine tower_lift_constElem_not_boundary hp hN u hli 1 SqZeroAlg.IsHomog.one ?_ ?_ ?_
    · intro e he
      exfalso
      apply he
      exact Fin.eq_zero e.1
    · have hD : D_prefix p 0 N = ((p : ℤ) - 1) * (N (Fin.last 0) : ℤ) := by
        unfold D_prefix
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, Fin.isValue, zero_add, pow_one, pow_zero]
        have h0 : (0 : Fin 1) = Fin.last 0 := rfl
        rw [h0]
      rw [hD] at hBk
      rw [pow_one, pow_zero]
      ring_nf at hBk ⊢
      linarith
    · intro hb
      rcases hb with ⟨η, _, hDη⟩
      have h0 := congrFun hDη (∅, tTopTail 0)
      have hL : towerDiff p 0 hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K 0) η
          (∅, tTopTail 0) = 0 := by
        rw [towerDiff_apply]
        have hτ0 : tPartialTau K (n := N (Fin.last 0)) 0 = 0 := by
          funext j; simp [tPartialTau]
        simp only [hτ0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
        refine Finset.sum_eq_zero fun e _ => ?_
        simp only [TowerMod.mulA_apply]
        refine Finset.sum_eq_zero fun J hJ => ?_
        have hJe : J = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hJ)
        subst hJe
        have he0 : (e.1 : ℕ) = 0 := by simp [Fin.eq_zero e.1]
        have hdeg1 : (divPow (fun a => (MvPolynomial.C
            (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ a) :
            MvPolynomial (Fin 0) K)) (p ^ (e.1 : ℕ))).IsHomog 1 := by
          rw [he0, pow_zero]
          exact divPow_isHomog _ 1
        have hc0 := hdeg1 ∅ (by simp)
        rw [hc0, zero_mul]
      have hR : tConstElem (N := N)
          (SqZeroAlg.map (MvPolynomial.C : K →+* MvPolynomial (Fin 0) K) (1 : SqZeroAlg K m))
          (tTopTail 0) (∅, tTopTail 0) = (1 : MvPolynomial (Fin 0) K) := by
        simp [tConstElem]
      rw [hL, hR] at h0
      exact zero_ne_one h0
  | succ k ih =>
    intro K _ _ m N hN u hli hpref hBk
    let N_prev : Fin (k + 1) → ℕ := fun j => N j.castSucc
    have hN_prev : Antitone N_prev := fun _ _ h => hN (Fin.castSucc_le_castSucc_iff.mpr h)
    have hpref_prev : ∀ r : Fin k,
        let N_r : Fin (r.1 + 1) → ℕ := fun j => N_prev ⟨j.1, by omega⟩
        let hN_r : Antitone N_r := fun _ _ h => hN_prev (Fin.mk_le_mk.mpr h)
        Bk p r.1 (layerSpace hN_r (fun i =>
            restrictFirst u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN_prev (Fin.zero_le _))⟩)) =
          2 * D_prefix p r.1 N_r := by
      intro r
      exact hpref ⟨r.1, by omega⟩
    have hpref_top : Bk p k (layerSpace hN_prev (restrictFirst u)) = 2 * D_prefix p k N_prev :=
      hpref ⟨k, Nat.lt_succ_self k⟩
    have hBk_prev : 2 * D_prefix p k N_prev - (p ^ (k + 1) : ℤ) <
        Bk p k (layerSpace hN_prev (restrictFirst u)) := by
      rw [hpref_top]
      have hpos : (0 : ℤ) < (p ^ (k + 1) : ℤ) := by exact_mod_cast pow_pos hp.pos (k + 1)
      linarith
    have hprev_ne : towerProd p hN_prev (restrictFirst u) ≠ 0 :=
      ih hN_prev (restrictFirst u) hli hpref_prev hBk_prev
    rw [towerProd_succ p hN u, ← tTopPrefixProd_full p hN u (towerProd p hN_prev (restrictFirst u))]
    refine tower_lift_constElem_not_boundary hp hN u hli
      (towerProd p hN_prev (restrictFirst u))
      (towerProd_isHomog hp.one_le hN_prev (restrictFirst u)) ?_ ?_ ?_
    · intro ⟨r, j⟩ hr
      have hr_lt : (r : ℕ) < k + 1 := by
        have h1 : (r : ℕ) ≤ k + 1 := Nat.le_of_lt_succ r.2
        have h2 : (r : ℕ) ≠ k + 1 := fun h => hr (Fin.ext h)
        omega
      let r₀ : Fin (k + 1) := ⟨r.1, hr_lt⟩
      let v_e : Fin m → K := u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩
      have hfactor : ∃ prod_rest : SqZeroAlg K m,
          towerProd p hN_prev (restrictFirst u) =
            prod_rest * (divPow v_e (p ^ (r : ℕ))) ^ (p - 1) := by
        have hr_mem : r₀ ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ r₀
        have hj_mem : (⟨j.1, j.2⟩ : Fin (N_prev r₀)) ∈ Finset.univ := Finset.mem_univ _
        refine ⟨(∏ j' ∈ Finset.univ.erase r₀, layerProd p hN_prev (restrictFirst u) j') *
          (∏ i ∈ Finset.univ.erase (⟨j.1, j.2⟩ : Fin (N_prev r₀)),
            (divPow (layerPrefix hN_prev (restrictFirst u) r₀ i) (p ^ (r₀ : ℕ))) ^ (p - 1)), ?_⟩
        calc
          towerProd p hN_prev (restrictFirst u) =
              layerProd p hN_prev (restrictFirst u) r₀ *
                ∏ j' ∈ Finset.univ.erase r₀, layerProd p hN_prev (restrictFirst u) j' := by
            unfold towerProd
            rw [← Finset.mul_prod_erase Finset.univ _ hr_mem]
          _ = ((divPow v_e (p ^ (r₀ : ℕ))) ^ (p - 1) *
                ∏ i ∈ Finset.univ.erase (⟨j.1, j.2⟩ : Fin (N_prev r₀)),
                  (divPow (layerPrefix hN_prev (restrictFirst u) r₀ i) (p ^ (r₀ : ℕ))) ^ (p - 1)) *
                ∏ j' ∈ Finset.univ.erase r₀, layerProd p hN_prev (restrictFirst u) j' := by
            congr 1
            unfold layerProd
            rw [← Finset.mul_prod_erase Finset.univ _ hj_mem]
            rfl
          _ = _ := by
            have hr_val : (r₀ : ℕ) = (r : ℕ) := rfl
            rw [hr_val]
            ring
      rcases hfactor with ⟨prod_rest, hfac⟩
      change towerProd p hN_prev (restrictFirst u) * divPow v_e (p ^ (r : ℕ)) = 0
      rw [hfac, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le,
        divPow_pow_char_eq_zero hp v_e (Nat.one_le_pow _ _ hp.pos), mul_zero]
    · have hD_succ : D_prefix p (k + 1) N =
          (D_prefixNat p k N_prev : ℤ) +
            ((p ^ (k + 2) : ℤ) - (p ^ (k + 1) : ℤ)) * (N (Fin.last (k + 1)) : ℤ) := by
        rw [D_prefixNat_cast hp.one_le]
        unfold D_prefix
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hD_succ] at hBk
      linarith
    · intro hb
      let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
      have hu0 : (fun j a => e0 (MvPolynomial.C (u j a))) = u := by
        ext j a; simp [e0]
      have hτ0 : (fun j => e0 (tPartialTau K (n := N (Fin.last (k + 1))) 0 j)) = 0 := by
        ext j; simp [tPartialTau, e0]
      have hz0_map : TowerMod.mapTower e0.toRingHom
          (tConstElem (N := N) (SqZeroAlg.map (MvPolynomial.C : K →+* MvPolynomial (Fin 0) K)
            (towerProd p hN_prev (restrictFirst u))) (tTopTail 0)) =
          tConstElem (N := N) (towerProd p hN_prev (restrictFirst u)) (tTopTail 0) := by
        ext ⟨S, J⟩
        simp only [TowerMod.mapTower_apply, tConstElem, SqZeroAlg.map_coeff]
        split_ifs <;> simp [e0]
      have hb0 := (isTBoundary_mapTower_equiv_iff e0 hN (p := p) (k := k + 1)
        (u := fun j a => MvPolynomial.C (u j a)) (τ := tPartialTau K 0)
        (h := 2 * (D_prefixNat p k N_prev : ℤ) +
          ((p ^ (k + 2) : ℤ) - 2 * (p ^ (k + 1) : ℤ)) * (N (Fin.last (k + 1)) : ℤ))
        (x := tConstElem (SqZeroAlg.map MvPolynomial.C (towerProd p hN_prev (restrictFirst u)))
          (tTopTail 0))).mpr hb
      rw [hu0, hτ0, hz0_map] at hb0
      rcases hb0 with ⟨η, _, hDη⟩
      let z₀ : TowerMod K m (k + 2) N := tConstElem (towerProd p hN_prev (restrictFirst u)) (tTopTail 0)
      have hz₀_ne : z₀ ≠ 0 := by
        intro h0
        apply hprev_ne
        ext S
        have h1 := congrFun h0 (S, tTopTail 0)
        simpa [z₀, tConstElem] using h1
      have hz₀_J : IsJWeight p (k + 1) (2 * D_prefix p k N_prev) z₀ := by
        intro S J hne
        by_contra h0
        simp only [z₀, tConstElem, ite_eq_right_iff, not_forall] at h0
        rcases h0 with ⟨rfl, hcoeff⟩
        have hS : S.card = D_prefixNat p k N_prev := by
          by_contra hSd
          exact hcoeff (towerProd_isHomog hp.one_le hN_prev (restrictFirst u) S hSd)
        have hsum : ∑ e ∈ tTopTail (k := k + 1) (N := N) 0,
            (2 * (p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) = 0 := by
          unfold tTopTail
          rw [Finset.sum_map]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp
        apply hne
        unfold jTowerWeight
        rw [hS, D_prefixNat_cast hp.one_le, hsum, add_zero]
      have hz₀_top : ∀ S J, z₀ (S, J) ≠ 0 →
          J.card = N (Fin.last (k + 1)) ∧ ∀ j : Fin (N (Fin.last (k + 1))), ⟨Fin.last (k + 1), j⟩ ∈ J := by
        intro S J h0
        simp only [z₀, tConstElem, ne_eq, ite_eq_right_iff, not_forall] at h0
        rcases h0 with ⟨rfl, _⟩
        refine ⟨by simpa using tTopTail_card (k := k + 1) (N := N) (Nat.zero_le _), fun j => ?_⟩
        simp [tTopTail, tTailSet]
      have hvan_prev : ∀ h' < 2 * D_prefix p k N_prev,
          TCohomVanishes p k
            (towerDiff p k hN_prev (fun i a => MvPolynomial.C (restrictFirst u i a)) MvPolynomial.X) h' := by
        intro h' hh'
        rw [← hpref_top] at hh'
        exact (tower_first_weight hp k (N_prev (Fin.last k)) hN_prev rfl (restrictFirst u) hli).1 h' hh'
      exact top_layer_cocycle_not_boundary hp hN u (2 * D_prefix p k N_prev) hvan_prev
        hz₀_ne hz₀_J hz₀_top ⟨η, hDη⟩

/-- **Theorem 4 (Divided-power form `∏ u_i^{[p^{lvl i} - 1]} ≠ 0`):**
    If `lvl : Fin (N 0) → ℕ` cuts out the antitone dimensions `N j` via `i < N j ↔ j < lvl i`
    and satisfies the prefix and top `Bk` conditions of Theorem 4, then
    `∏ i : Fin (N 0), divPow (u i) (p ^ lvl i - 1) ≠ 0`. -/
theorem tower_prod_divPow_ne_zero {p : ℕ} (hp : p.Prime)
    {k : ℕ} {K : Type*} [Field K] [CharP K p] {m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (hli : LinearIndependent K u)
    (lvl : Fin (N 0) → ℕ) (hlvl_le : ∀ i : Fin (N 0), lvl i ≤ k + 1)
    (hcut : ∀ (j : Fin (k + 1)) (i : Fin (N 0)), (i : ℕ) < N j ↔ (j : ℕ) < lvl i)
    (hpref : ∀ r : Fin k,
      let N_r : Fin (r.1 + 1) → ℕ := fun j => N ⟨j.1, by omega⟩
      let hN_r : Antitone N_r := fun _ _ h => hN (Fin.mk_le_mk.mpr h)
      Bk p r.1 (layerSpace hN_r (fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le _))⟩)) =
        2 * D_prefix p r.1 N_r)
    (hBk : 2 * D_prefix p k N - (p ^ (k + 1) : ℤ) < Bk p k (layerSpace hN u)) :
    (∏ i : Fin (N 0), divPow (u i) (p ^ lvl i - 1)) ≠ 0 := by
  intro h0
  have hprod0 := tower_prod_ne_zero hp k hN u hli hpref hBk
  rw [← towerProd_eq_divPow_prod hp hN u lvl hlvl_le hcut, h0, smul_zero] at hprod0
  exact hprod0 rfl

/-- **Corollary 5 (`cor:k0-supp`, p. 3):**
    For `k = 0` and ANY prime `p` (including `p = 2`), if every nonzero subspace `W ≤ U`
    satisfies `|supp W| ≥ (2 dim W - 1)(p - 1)`, then `∏_{i=1}^n (divPow (u_i) 1)^{p-1} ≠ 0`
    (equivalently `∏_{i=1}^n divPow (u_i) (p - 1) ≠ 0`). -/
theorem corollary_one_layer_support {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (hsupp : ∀ W ≤ rowSpace (Matrix.of u), W ≠ ⊥ →
      (2 * Module.finrank K W - 1) * (p - 1) ≤ (subspaceSupp W).card) :
    (∏ i : Fin n, (divPow (u i) 1) ^ (p - 1)) ≠ 0 := by
  let N : Fin 1 → ℕ := fun _ => n
  have hN : Antitone N := fun _ _ _ => le_rfl
  have hlayer : layerSpace hN u = fun _ => rowSpace (Matrix.of u) := by
    ext j v; rfl
  have hBk : 2 * D_prefix p 0 N - (p ^ 1 : ℤ) < Bk p 0 (layerSpace hN u) := by
    obtain ⟨S, hS⟩ := exists_subset_Bk_eq p 0 (layerSpace hN u)
    rw [hS, hlayer]
    have hD : D_prefix p 0 N = ((p : ℤ) - 1) * (n : ℤ) := by
      unfold D_prefix; rw [Fin.sum_univ_one]; simp [N]
    have hsumA :
        ∑ j : Fin 1, A_coeff p (j : ℕ) * (Module.finrank K (rowSpace (Matrix.of u)) : ℤ) =
          2 * ((p : ℤ) - 1) * (n : ℤ) := by
      rw [Fin.sum_univ_one]
      have hdim : Module.finrank K (rowSpace (Matrix.of u)) = n := by
        rw [show rowSpace (Matrix.of u) = Submodule.span K (Set.range u) from rfl,
          finrank_span_eq_card hli, Fintype.card_fin]
      rw [hdim]; simp [A_coeff]
    rw [hD, hsumA]
    unfold BkTerm
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.isValue, E_coeff, ↓reduceIte, add_zero]
    have hA0 : A_coeff p 0 = 2 * ((p : ℤ) - 1) := by simp [A_coeff]
    rw [hA0]
    by_cases hdim0 : supportDim (rowSpace (Matrix.of u)) S = 0
    · rw [hdim0, Nat.cast_zero, mul_zero, sub_zero]
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hS_nn : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
      linarith
    · have hW_ne : supportedOn (rowSpace (Matrix.of u)) S ≠ ⊥ := by
        intro hbot
        apply hdim0
        unfold supportDim
        rw [hbot, finrank_bot]
      have hd_pos : 1 ≤ supportDim (rowSpace (Matrix.of u)) S := Nat.pos_of_ne_zero hdim0
      have hW_supp := hsupp (supportedOn (rowSpace (Matrix.of u)) S)
        (supportedOn_le (rowSpace (Matrix.of u)) S) hW_ne
      have hsub : subspaceSupp (supportedOn (rowSpace (Matrix.of u)) S) ⊆ S := by
        intro a ha
        rw [subspaceSupp, Finset.mem_filter] at ha
        rcases ha.2 with ⟨w, hw, hwa⟩
        by_contra haS
        exact hwa (hw.2 a haS)
      have hle_S : (2 * supportDim (rowSpace (Matrix.of u)) S - 1) * (p - 1) ≤ S.card :=
        hW_supp.trans (Finset.card_le_card hsub)
      have hle_SZ : (2 * (supportDim (rowSpace (Matrix.of u)) S : ℤ) - 1) * ((p : ℤ) - 1) ≤ (S.card : ℤ) := by
        zify [show 1 ≤ 2 * supportDim (rowSpace (Matrix.of u)) S by omega, hp.one_le] at hle_S
        exact hle_S
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      linarith
  have hprod := tower_prod_ne_zero hp 0 hN u hli (fun r => Fin.elim0 r) hBk
  simpa [towerProd, layerProd, layerPrefix] using hprod

/-- **Section 7.1 (Low-degree annihilator characterization):**
    For `k = 0` and any prime `p`, if `f : SqZeroAlg K m` is homogeneous of degree `b` and
    `B_1(U) > 2(p - 1)n - p + 2b`, then `f * ∏_{i=1}^n (divPow (u_i) 1)^{p - 1} = 0 ↔ f ∈ (u₁, ..., uₙ)`. -/
theorem annihilator_low_degree {K : Type*} [Field K] {m n p b : ℕ} [CharP K p]
    (hp : p.Prime) (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (f : SqZeroAlg K m) (hf : f.IsHomog b)
    (hBk : 2 * ((p : ℤ) - 1) * (n : ℤ) - (p : ℤ) + 2 * (b : ℤ) <
      Bk p 0 (fun _ => rowSpace (Matrix.of u))) :
    f * (∏ i : Fin n, (divPow (u i) 1) ^ (p - 1)) = 0 ↔
      f ∈ Ideal.span (Set.range fun j : Fin n => divPow (u j) 1) := by
  constructor
  · intro hmul0
    by_contra hf_not_mem
    let N : Fin 1 → ℕ := fun _ => n
    have hN : Antitone N := fun _ _ _ => le_rfl
    have hlayer : layerSpace hN u = fun _ => rowSpace (Matrix.of u) := by
      ext j v; rfl
    rw [← hlayer] at hBk
    have hf_ann : ∀ e : LayerIdx 1 N, e.1 ≠ Fin.last 0 →
        f * divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)) = 0 := by
      intro e he; exact absurd (Fin.eq_zero e.1) he
    have hBk' : 2 * (b : ℤ) + 2 * ((p ^ 1 : ℤ) - (p ^ 0 : ℤ)) * (N (Fin.last 0) : ℤ) -
        (p ^ 1 : ℤ) < Bk p 0 (layerSpace hN u) := by
      simp only [pow_one, pow_zero, N] at hBk ⊢
      linarith
    have hbase : ¬ IsTBoundary p 0
        (towerDiff p 0 hN (fun j a => MvPolynomial.C (u j a)) (tPartialTau K 0))
        (2 * (b : ℤ) + ((p ^ 1 : ℤ) - 2 * (p ^ 0 : ℤ)) * (N (Fin.last 0) : ℤ))
        (tConstElem (SqZeroAlg.map MvPolynomial.C f) (tTopTail 0)) := by
      rintro ⟨y, _, hDy⟩
      apply hf_not_mem
      let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
      have htail0 : tTopTail (k := 0) (N := N) 0 = Finset.univ := by
        ext ⟨r, x⟩
        simp only [tTopTail, tTailSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨⟨x.1, x.2⟩, Nat.zero_le _, by rw [Fin.eq_zero r]; rfl⟩
      have hτ0 : tPartialTau K (n := N (Fin.last 0)) 0 = fun _ => (0 : MvPolynomial (Fin 0) K) := by
        funext j; simp [tPartialTau]
      let eJ : Fin n → LayerIdx 1 N := fun j => ⟨Fin.last 0, ⟨j.1, j.2⟩⟩
      let y_comp : Fin n → SqZeroAlg K m := fun j =>
        ⟨fun S => e0 (y (S, (Finset.univ : Finset (LayerIdx 1 N)).erase (eJ j)))⟩
      have he0_C : ∀ c : K, e0 (MvPolynomial.C c) = c := fun c => by simp [e0]
      have hf_eq : f = ∑ j : Fin n,
          (((TowerMod.extSign (eJ j) Finset.univ : ℤ) : K) • y_comp j) * divPow (u j) 1 := by
        ext S
        have hq := congrArg e0 (congrFun hDy (S, Finset.univ))
        rw [towerDiff_apply] at hq
        simp only [tConstElem, htail0, ite_true, SqZeroAlg.map_coeff, he0_C] at hq
        rw [← hq]
        simp only [Finset.sum_apply, hτ0, zero_smul, Finset.sum_const_zero, add_zero,
          TowerMod.mulA_apply, TowerMod.eps_apply, Finset.mem_univ, ite_true,
          SqZeroAlg.sum_coeff, SqZeroAlg.mul_coeff, SqZeroAlg.smul_coeff, map_sum, map_mul]
        have hsum_layer : ∀ g : LayerIdx 1 N → K,
            (∑ e : LayerIdx 1 N, g e) = ∑ j : Fin n, g (eJ j) := by
          intro g
          refine Finset.sum_bij (fun (e : LayerIdx 1 N) _ => (⟨e.2.1, e.2.2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun ⟨r₁, i₁⟩ _ ⟨r₂, i₂⟩ _ h => by
              have h1 := Fin.eq_zero r₁; have h2 := Fin.eq_zero r₂
              subst h1; subst h2
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val h))))
            (fun j _ => ⟨eJ j, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun ⟨r, i⟩ _ => by
              have hr : r = Fin.last 0 := Fin.eq_zero r
              subst hr; rfl)
        rw [hsum_layer]
        refine Finset.sum_congr rfl fun j _ => ?_
        have heJ_fst : ((eJ j).1 : ℕ) = 0 := by simp [eJ]
        have hcomm : ∑ J ∈ S.powerset,
            e0 ((divPow (fun a => MvPolynomial.C (u ⟨↑(eJ j).2,
              Nat.lt_of_lt_of_le (eJ j).2.2 (hN (Fin.zero_le (eJ j).1))⟩ a))
              (p ^ ((eJ j).1 : ℕ))).coeff J) *
            (e0 ((TowerMod.extSign (eJ j) Finset.univ : ℤ) : MvPolynomial (Fin 0) K) *
              e0 (y (S \ J, Finset.univ.erase (eJ j)))) =
            ∑ J ∈ S.powerset,
              ((TowerMod.extSign (eJ j) Finset.univ : ℤ) : K) * (y_comp j).coeff (S \ J) *
                (divPow (u j) 1).coeff J := by
          refine Finset.sum_congr rfl fun J _ => ?_
          have hlin : e0 ((divPow (fun a => MvPolynomial.C (u ⟨↑(eJ j).2,
                Nat.lt_of_lt_of_le (eJ j).2.2 (hN (Fin.zero_le (eJ j).1))⟩ a))
                (p ^ ((eJ j).1 : ℕ))).coeff J) =
              (divPow (u j) 1).coeff J := by
            have hmv_eq : (fun a => (MvPolynomial.C (u ⟨↑(eJ j).2,
                Nat.lt_of_lt_of_le (eJ j).2.2 (hN (Fin.zero_le (eJ j).1))⟩ a) :
                MvPolynomial (Fin 0) K)) = fun a => MvPolynomial.C (u j a) := rfl
            rw [heJ_fst, pow_zero, hmv_eq, ← map_divPow MvPolynomial.C (u j) 1, SqZeroAlg.map_coeff, he0_C]
          have hsign : e0 ((TowerMod.extSign (eJ j) Finset.univ : ℤ) :
              MvPolynomial (Fin 0) K) =
              ((TowerMod.extSign (eJ j) Finset.univ : ℤ) : K) := by
            rw [map_intCast]
          rw [hlin, hsign]
          change _ = ((TowerMod.extSign (eJ j) Finset.univ : ℤ) : K) *
            e0 (y (S \ J, Finset.univ.erase (eJ j))) * _
          ring
        rw [hcomm]
        refine Finset.sum_nbij' (fun J => S \ J) (fun J => S \ J)
          (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ))
          (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ))
          (fun J hJ => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)])
      rw [hf_eq]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hne := tower_lift_constElem_not_boundary hp hN u hli f hf hf_ann hBk' hbase
    have heq : tTopPrefixProd p hN u f (N (Fin.last 0)) =
        f * (∏ i : Fin n, (divPow (u i) 1) ^ (p - 1)) := by
      rw [tTopPrefixProd_full]
      rfl
    exact hne (heq ▸ hmul0)
  · intro hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, rfl⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hp.one_le,
        divPow_pow_char_eq_zero hp (u j) le_rfl, zero_mul]
    · rw [zero_mul]
    · intro x y _ _ hx hy; rw [add_mul, hx, hy, add_zero]
    · intro r x _ hx
      change (r * x) * (∏ i : Fin n, (divPow (u i) 1) ^ (p - 1)) = 0
      rw [mul_assoc, hx, mul_zero]

end Theorem4AndConsequences

end AdditiveBases.PrimePower
