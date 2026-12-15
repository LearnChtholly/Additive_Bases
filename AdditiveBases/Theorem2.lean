/-
  AdditiveBases/Theorem2.lean
  Section 7 of "Additive bases over prime fields via a weighted Koszul complex":
  - Theorem 2 (`theorem2_product_nonzero` and `theorem2_product_nonzero_of_supp`):
    Over a field `K` of odd prime characteristic `p`, if `B(U) > 2(p - 1)n - p`
    (equivalently `|supp W| ≥ (2 dim W - 1)(p - 1)` for every nonzero `W ≤ U`),
    then `N(U) = ∏_{i=1}^n u_i^{p-1} ≠ 0` in `A`.
  - "A further consequence" (`theorem2_further_consequence`, p. 6):
    For homogeneous `f ∈ A_k`, if `B(U) > 2(p - 1)n - p + 2k`, then
    `f * N(U) = 0 ↔ f ∈ (u₁, ..., uₙ)`.
-/
import AdditiveBases.FirstWeight
import AdditiveBases.Nullstellensatz

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

section Section7

/-! ### Partial parameter complexes `C_i` (`t_0, ..., t_{i-1}` free, rest zero) -/

/-- Evaluate the last variable `X (Fin.last i)` to `0` and keep `X j.castSucc ↦ X j`. -/
def evalLastHom (K : Type*) [CommRing K] (i : ℕ) :
    MvPolynomial (Fin (i + 1)) K →+* MvPolynomial (Fin i) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)

@[simp] lemma evalLastHom_C (K : Type*) [CommRing K] (i : ℕ) (c : K) :
    evalLastHom K i (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalLastHom]

@[simp] lemma evalLastHom_X_last (K : Type*) [CommRing K] (i : ℕ) :
    evalLastHom K i (MvPolynomial.X (Fin.last i)) = 0 := by
  simp [evalLastHom]

@[simp] lemma evalLastHom_X_castSucc (K : Type*) [CommRing K] (i : ℕ) (j : Fin i) :
    evalLastHom K i (MvPolynomial.X j.castSucc) = MvPolynomial.X j := by
  simp [evalLastHom]

/-- Parameter tuple `τ_i` for the complex `C_i`: first `i` variables free, remaining zero. -/
def partialTau (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) : Fin n → MvPolynomial (Fin i) K :=
  fun j => if h : (j : ℕ) < i then MvPolynomial.X ⟨(j : ℕ), h⟩ else 0

lemma evalLastHom_partialTau (K : Type*) [CommRing K] {n : ℕ} (i : ℕ) (j : Fin n) :
    evalLastHom K i (partialTau K (i + 1) j) = partialTau K i j := by
  unfold partialTau
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) < i + 1 := by omega
    rw [dite_eq_left h2, dite_eq_left h1]
    have hcast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = (⟨(j : ℕ), h1⟩ : Fin i).castSucc := by
      ext; simp
    rw [hcast, evalLastHom_X_castSucc]
  · by_cases h2 : (j : ℕ) < i + 1
    · rw [dite_eq_left h2, dite_eq_right h1]
      have hlast : (⟨(j : ℕ), h2⟩ : Fin (i + 1)) = Fin.last i := by
        ext; simp; omega
      rw [hlast, evalLastHom_X_last]
    · rw [dite_eq_right h2, dite_eq_right h1, map_zero]

/-- Vanishing of cohomology in `C_i` below `B(U) - p (n - i)` for `i ≤ n`. -/
lemma cohomVanishes_partialTau {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (i : ℕ) (hi : i ≤ n) :
    ∀ h : ℤ, h < (BU p (rowSpace (Matrix.of u)) : ℤ) - (p : ℤ) * ((n - i : ℕ) : ℤ) →
      CohomVanishes p
        (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K i)) h := by
  have hC := (proposition7 hp hp2 n u hli).1
  let e_split : Fin n ≃ Fin ((n - i) + i) :=
    { toFun := fun j =>
        if h : (j : ℕ) < i then ⟨(n - i) + (j : ℕ), by omega⟩
        else ⟨(j : ℕ) - i, by omega⟩
      invFun := fun k =>
        if h : (k : ℕ) < n - i then ⟨i + (k : ℕ), by omega⟩
        else ⟨(k : ℕ) - (n - i), by omega⟩
      left_inv := fun j => by
        ext
        by_cases h : (j : ℕ) < i
        · simp only [dite_eq_left h]
          have hge : ¬ (n - i) + (j : ℕ) < n - i := by omega
          simp only [dite_eq_right hge]; omega
        · simp only [dite_eq_right h]
          have hlt : (j : ℕ) - i < n - i := by omega
          simp only [dite_eq_left hlt]; omega
      right_inv := fun k => by
        ext
        by_cases h : (k : ℕ) < n - i
        · simp only [dite_eq_left h]
          have hge : ¬ i + (k : ℕ) < i := by omega
          simp only [dite_eq_right hge]; omega
        · simp only [dite_eq_right h]
          have hlt : (k : ℕ) - (n - i) < i := by omega
          simp only [dite_eq_left hlt]; omega }
  let e := renameRingEquiv K e_split
  have hC' : ∀ h' < (BU p (rowSpace (Matrix.of u)) : ℤ),
      CohomVanishes p
        (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (fun j => e (MvPolynomial.X j))) h' := by
    intro h' hh'
    have h1 := (cohomVanishes_mapExt_equiv_iff e (p := p)
      (u := fun j a => MvPolynomial.C (u j a)) (τ := MvPolynomial.X) (h := h')).mpr (hC h' hh')
    have hu : (fun j a => e (MvPolynomial.C (u j a))) = fun j a => MvPolynomial.C (u j a) := by
      ext j a; simp [e]
    simpa only [hu] using h1
  have hdrop := evalDropHom_vanishing hp u (n - i) i (fun j => e (MvPolynomial.X j))
    (BU p (rowSpace (Matrix.of u)) : ℤ) hC'
  have hτ_eq : (fun j => evalDropHom K (n - i) i (e (MvPolynomial.X j))) = partialTau K i := by
    funext j
    simp only [e, renameRingEquiv_X, evalDropHom_X, partialTau]
    by_cases hj : (j : ℕ) < i
    · have hej : (e_split j : ℕ) = (n - i) + (j : ℕ) := by simp [e_split, dite_eq_left hj]
      have hge : ¬ (e_split j : ℕ) < n - i := by omega
      rw [dite_eq_right hge, dite_eq_left hj]
      congr 1; ext; simp [hej]
    · have hej : (e_split j : ℕ) = (j : ℕ) - i := by simp [e_split, dite_eq_right hj]
      have hlt : (e_split j : ℕ) < n - i := by omega
      rw [dite_eq_left hlt, dite_eq_right hj]
  rwa [hτ_eq] at hdrop

/-! ### Explicit representatives `w_i = f * (u_0 ... u_{i-1})^{p-1} e_i ∧ ... ∧ e_{n-1}` -/

/-- Tail exterior basis subset `{j : Fin n | i ≤ j}`. -/
private def tailSet (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => i ≤ (j : ℕ)

private lemma tailSet_card {n i : ℕ} (hi : i ≤ n) : (tailSet n i).card = n - i := by
  have hbij : (tailSet n i).card = (Finset.univ : Finset (Fin (n - i))).card := by
    refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ tailSet n i) =>
      (⟨(j : ℕ) - i, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - i)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : (a : ℕ) - i = (b : ℕ) - i := congrArg Fin.val hab
      ext; omega
    · intro b _
      refine ⟨⟨i + (b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext; simp
  simpa using hbij

/-- Prefix product `f * ∏_{j < i} u_j^{p-1}` in `SqZeroAlg K m`. -/
private def prefixProd {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : SqZeroAlg K m) (i : ℕ) : SqZeroAlg K m :=
  f * ∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i),
        (SqZeroAlg.linForm (u j)) ^ (p - 1)

private lemma prefixProd_zero {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : SqZeroAlg K m) :
    prefixProd p u f 0 = f := by
  unfold prefixProd
  have hempty : (Finset.univ.filter fun j : Fin n => (j : ℕ) < 0) = ∅ := by
    ext j; simp
  rw [hempty, Finset.prod_empty, mul_one]

private lemma prefixProd_full {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : SqZeroAlg K m) :
    prefixProd p u f n = f * prodPow p u := by
  unfold prefixProd prodPow
  have huniv : (Finset.univ.filter fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rw [huniv]

private lemma prefixProd_succ {K : Type*} [CommRing K] {m n : ℕ} (p : ℕ)
    (u : Fin n → Fin m → K) (f : SqZeroAlg K m) {i : ℕ} (hi : i < n) :
    prefixProd p u f (i + 1) =
      (SqZeroAlg.linForm (u ⟨i, hi⟩)) ^ (p - 1) * prefixProd p u f i := by
  unfold prefixProd
  have hset : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert (⟨i, hi⟩ : Fin n) (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i) := by
    simp
  rw [hset, Finset.prod_insert hnot]
  ring

private lemma prefixProd_isHomog {K : Type*} [CommRing K] {m n : ℕ} (p k : ℕ)
    (u : Fin n → Fin m → K) {f : SqZeroAlg K m} (hf : f.IsHomog k) {i : ℕ} (hi : i ≤ n) :
    (prefixProd p u f i).IsHomog (k + i * (p - 1)) := by
  unfold prefixProd
  have hcard : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card = i := by
    have hbij : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card =
        (Finset.univ : Finset (Fin i)).card := by
      refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < i) =>
        (⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩ : Fin i))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a _ b _ hab
        exact Fin.ext (congrArg (fun x : Fin i => (x : ℕ)) hab)
      · intro b _
        refine ⟨⟨(b : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by ext; simp⟩
    simpa using hbij
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i),
      (SqZeroAlg.linForm (u j)) ^ (p - 1)).IsHomog (i * (p - 1)) := by
    have h1 := SqZeroAlg.IsHomog.prod
      (Finset.univ.filter fun j : Fin n => (j : ℕ) < i)
      (fun _ => p - 1)
      (fun j => (SqZeroAlg.linForm (u j)) ^ (p - 1))
      (fun j _ => by simpa using (SqZeroAlg.IsHomog.linForm (u j)).pow (p - 1))
    simpa [Finset.sum_const, smul_eq_mul, hcard] using h1
  exact hf.mul hprod

/-- Constant-coefficient element `a ⊗ e_I` in `ExtMod (MvPolynomial (Fin d) K) m n`. -/
private def constElem {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : SqZeroAlg K m) (I : Finset (Fin n)) : ExtMod (MvPolynomial (Fin d) K) m n :=
  fun q => if q.2 = I then MvPolynomial.C (a.coeff q.1) else 0

private lemma constElem_isWeight {K : Type*} [CommRing K] {m n p e : ℕ} (d : ℕ)
    {a : SqZeroAlg K m} (ha : a.IsHomog e) (I : Finset (Fin n)) :
    ExtMod.IsWeight p (2 * (e : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ)) (constElem d a I) := by
  intro S J hne
  simp only [constElem]
  split_ifs with hJI
  · subst hJI
    have hSe : S.card ≠ e := by
      intro hcard
      apply hne
      unfold ExtMod.elemWeight
      rw [hcard]
    rw [ha S hSe, map_zero]
  · rfl

private lemma mapExt_evalLastHom_constElem {K : Type*} [CommRing K] {m n : ℕ} (i : ℕ)
    (a : SqZeroAlg K m) (I : Finset (Fin n)) :
    ExtMod.mapExt (evalLastHom K i) (constElem (i + 1) a I) = constElem i a I := by
  ext ⟨S, J⟩
  simp only [ExtMod.mapExt_apply, constElem]
  split_ifs <;> simp

private lemma mulA_constElem {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (b a : SqZeroAlg K m) (I : Finset (Fin n)) :
    ExtMod.mulA (SqZeroAlg.map MvPolynomial.C b) (constElem d a I) = constElem d (b * a) I := by
  ext ⟨S, J⟩
  simp only [ExtMod.mulA_apply, SqZeroAlg.map_coeff, constElem, SqZeroAlg.mul_coeff, map_sum,
    map_mul]
  split_ifs with hJI
  · rfl
  · simp

private lemma eps_constElem_of_mem {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : SqZeroAlg K m) {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) :
    ExtMod.eps j (constElem d a I) = 0 := by
  ext ⟨S, J⟩
  simp only [ExtMod.eps_apply, constElem, Pi.zero_apply]
  split_ifs with hjJ hJI
  · exfalso
    have hnot : j ∉ J.erase j := Finset.notMem_erase j J
    rw [hJI] at hnot
    exact hnot hj
  · simp
  · rfl

private lemma iota_constElem_of_notMem {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : SqZeroAlg K m) {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I) :
    ExtMod.iota j (constElem d a I) = 0 := by
  ext ⟨S, J⟩
  simp only [ExtMod.iota_apply, constElem, Pi.zero_apply]
  by_cases hjJ : j ∉ J
  · rw [ite_eq_left hjJ]
    have hne : insert j J ≠ I := fun heq => hj (heq ▸ Finset.mem_insert_self j J)
    rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right hjJ]

private lemma iota_constElem_tailSet {K : Type*} [CommRing K] {m n : ℕ} (d : ℕ)
    (a : SqZeroAlg K m) {i : ℕ} (hi : i < n) :
    ExtMod.iota (⟨i, hi⟩ : Fin n) (constElem d a (tailSet n i)) =
      constElem d a (tailSet n (i + 1)) := by
  ext ⟨S, J⟩
  simp only [ExtMod.iota_apply, constElem]
  have hins : insert (⟨i, hi⟩ : Fin n) (tailSet n (i + 1)) = tailSet n i := by
    ext x
    simp only [Finset.mem_insert, tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  have hnot_mem : (⟨i, hi⟩ : Fin n) ∉ tailSet n (i + 1) := by
    simp [tailSet]
  by_cases hJ : J = tailSet n (i + 1)
  · subst hJ
    rw [ite_eq_left hnot_mem, ite_eq_left hins, ite_eq_left rfl]
    have hfilt : ((tailSet n (i + 1)).filter (· < (⟨i, hi⟩ : Fin n))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, tailSet, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hx hlt
      have : (x : ℕ) < i := hlt
      omega
    have hsign : ExtMod.extSign (⟨i, hi⟩ : Fin n) (tailSet n (i + 1)) = 1 := by
      unfold ExtMod.extSign
      rw [hfilt, Finset.card_empty, pow_zero]
    rw [hsign, Int.cast_one, one_mul]
  · rw [ite_eq_right hJ]
    by_cases hjJ : (⟨i, hi⟩ : Fin n) ∉ J
    · rw [ite_eq_left hjJ]
      have hne : insert (⟨i, hi⟩ : Fin n) J ≠ tailSet n i := by
        intro heq
        apply hJ
        have h1 := congrArg (fun T : Finset (Fin n) => T.erase (⟨i, hi⟩ : Fin n)) heq
        rw [Finset.erase_insert hjJ, ← hins, Finset.erase_insert hnot_mem] at h1
        exact h1
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hjJ]

/-- Connecting step identity in Section 7:
    `D_{i+1}(z_{i+1}) = t_i • w_{i+1}` (with sign `+1`!). -/
private lemma koszulDiff_constElem_step {K : Type*} [CommRing K] {m n p : ℕ}
    [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (f : SqZeroAlg K m) {i : ℕ} (hi : i < n) :
    ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K (i + 1))
      (constElem (i + 1) (prefixProd p u f i) (tailSet n i)) =
    (MvPolynomial.X (Fin.last i) : MvPolynomial (Fin (i + 1)) K) •
      constElem (i + 1) (prefixProd p u f (i + 1)) (tailSet n (i + 1)) := by
  rw [ExtMod.koszulDiff_apply]
  -- Every `ε`-term vanishes!
  have heps_zero : ∀ j : Fin n,
      ExtMod.mulA (SqZeroAlg.linForm (fun a => MvPolynomial.C (u j a)))
        (ExtMod.eps j (constElem (i + 1) (prefixProd p u f i) (tailSet n i))) = 0 := by
    intro j
    by_cases hji : (j : ℕ) < i
    · -- `prefixProd` already has `u_j^{p-1}`, so `u_j * prefixProd = 0` by `u_j^p = 0`!
      rw [← ExtMod.eps_mulA, ← SqZeroAlg.map_linForm MvPolynomial.C (u j), mulA_constElem]
      have hmul0 : SqZeroAlg.linForm (u j) * prefixProd p u f i = 0 := by
        unfold prefixProd
        have hjmem : j ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
        rw [← Finset.mul_prod_erase _ _ hjmem]
        have hpow0 : SqZeroAlg.linForm (u j) * (SqZeroAlg.linForm (u j)) ^ (p - 1) = 0 := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
          exact SqZeroAlg.linForm_pow_char_eq_zero hp (u j)
        calc SqZeroAlg.linForm (u j) *
              (f * ((SqZeroAlg.linForm (u j)) ^ (p - 1) *
                ∏ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).erase j,
                  (SqZeroAlg.linForm (u k)) ^ (p - 1)))
            = (SqZeroAlg.linForm (u j) * (SqZeroAlg.linForm (u j)) ^ (p - 1)) *
              (f * ∏ k ∈ (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).erase j,
                (SqZeroAlg.linForm (u k)) ^ (p - 1)) := by ring
          _ = 0 := by rw [hpow0, zero_mul]
      rw [hmul0]
      have hconst0 : constElem (i + 1) (0 : SqZeroAlg K m) (tailSet n i) = 0 := by
        ext ⟨S, J⟩; simp [constElem]
      rw [hconst0, map_zero]
    · -- `j ≥ i`, so `j ∈ tailSet n i`, hence `eps j` kills it!
      have hjmem : j ∈ tailSet n i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
      rw [eps_constElem_of_mem (i + 1) _ hjmem, ExtMod.mulA_zero_right]
  -- For the `ι`-sum, only `j = ⟨i, hi⟩` survives!
  have hsum_single :
      ∑ j : Fin n,
        (ExtMod.mulA (SqZeroAlg.linForm (fun a => MvPolynomial.C (u j a)))
          (ExtMod.eps j (constElem (i + 1) (prefixProd p u f i) (tailSet n i))) +
        partialTau K (i + 1) j •
          ExtMod.mulA ((SqZeroAlg.linForm (fun a => MvPolynomial.C (u j a))) ^ (p - 1))
            (ExtMod.iota j (constElem (i + 1) (prefixProd p u f i) (tailSet n i)))) =
      partialTau K (i + 1) ⟨i, hi⟩ •
        ExtMod.mulA ((SqZeroAlg.linForm (fun a => MvPolynomial.C (u ⟨i, hi⟩ a))) ^ (p - 1))
          (ExtMod.iota ⟨i, hi⟩ (constElem (i + 1) (prefixProd p u f i) (tailSet n i))) := by
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · rw [heps_zero, zero_add]
    · intro j _ hjne
      rw [heps_zero, zero_add]
      by_cases hlt : (j : ℕ) < i
      · have hnot : j ∉ tailSet n i := by simp [tailSet]; omega
        rw [iota_constElem_of_notMem (i + 1) _ hnot, ExtMod.mulA_zero_right, smul_zero]
      · have hge : ¬ (j : ℕ) < i + 1 := by
          have : (j : ℕ) ≠ i := fun h => hjne (Fin.ext h)
          omega
        simp only [partialTau, dite_eq_right hge, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum_single]
  have hτ_last : partialTau K (i + 1) ⟨i, hi⟩ = MvPolynomial.X (Fin.last i) := by
    simp only [partialTau, dite_eq_left (Nat.lt_succ_self i)]
    rfl
  rw [hτ_last, iota_constElem_tailSet (i + 1) _ hi,
      ← SqZeroAlg.map_linForm MvPolynomial.C (u ⟨i, hi⟩), ← map_pow,
      mulA_constElem, ← prefixProd_succ p u f hi]

/-- Base case `i = 0`: if `f e_0 ∧ ... ∧ e_{n-1}` is a boundary in `C_0`,
    then `f ∈ (u_0, ..., u_{n-1})` in `SqZeroAlg K m`. -/
private lemma mem_ideal_of_constElem_zero_boundary {K : Type*} [CommRing K] {m n p : ℕ}
    (u : Fin n → Fin m → K) (f : SqZeroAlg K m) (h : ℤ)
    (hbdry : IsBoundary p
      (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K 0)) h
      (constElem 0 f (tailSet n 0))) :
    f ∈ Ideal.span (Set.range fun j : Fin n => SqZeroAlg.linForm (u j)) := by
  rcases hbdry with ⟨y, _, hDy⟩
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have htail0 : tailSet n 0 = Finset.univ := by ext j; simp [tailSet]
  have hτ0 : partialTau K (n := n) 0 = fun (_ : Fin n) => (0 : MvPolynomial (Fin 0) K) := by
    funext j; simp [partialTau]
  let y_comp : Fin n → SqZeroAlg K m := fun j =>
    ⟨fun S => e0 (y (S, (Finset.univ : Finset (Fin n)).erase j))⟩
  have he0_C : ∀ c : K, e0 (MvPolynomial.C c) = c := fun c => by simp [e0]
  have hf_eq : f = ∑ j : Fin n,
      (((ExtMod.extSign j Finset.univ : ℤ) : K) • y_comp j) * SqZeroAlg.linForm (u j) := by
    ext S
    have hq := congrArg e0 (congrFun hDy (S, Finset.univ))
    rw [ExtMod.koszulDiff_apply] at hq
    simp only [constElem, htail0, ite_true, he0_C] at hq
    rw [← hq]
    simp only [Finset.sum_apply, hτ0, zero_smul, add_zero, ExtMod.mulA_apply,
      ExtMod.eps_apply, Finset.mem_univ, ite_true, SqZeroAlg.sum_coeff,
      SqZeroAlg.mul_coeff, SqZeroAlg.smul_coeff, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : ∑ J ∈ S.powerset,
        e0 ((SqZeroAlg.linForm (fun a => MvPolynomial.C (u j a))).coeff J) *
        (e0 ((ExtMod.extSign j Finset.univ : ℤ) : MvPolynomial (Fin 0) K) *
          e0 (y (S \ J, Finset.univ.erase j))) =
        ∑ J ∈ S.powerset,
          ((ExtMod.extSign j Finset.univ : ℤ) : K) * (y_comp j).coeff (S \ J) *
            (SqZeroAlg.linForm (u j)).coeff J := by
      refine Finset.sum_congr rfl fun J _ => ?_
      have hlin : e0 ((SqZeroAlg.linForm (fun a => MvPolynomial.C (u j a))).coeff J) =
          (SqZeroAlg.linForm (u j)).coeff J := by
        rw [← SqZeroAlg.map_linForm MvPolynomial.C (u j), SqZeroAlg.map_coeff, he0_C]
      have hsign : e0 ((ExtMod.extSign j Finset.univ : ℤ) : MvPolynomial (Fin 0) K) =
          ((ExtMod.extSign j Finset.univ : ℤ) : K) := by
        rw [map_intCast]
      rw [hlin, hsign]
      change _ = ((ExtMod.extSign j Finset.univ : ℤ) : K) *
        e0 (y (S \ J, Finset.univ.erase j)) * _
      ring
    rw [hcomm]
    refine Finset.sum_nbij' (fun J => S \ J) (fun J => S \ J) ?_ ?_ ?_ ?_ ?_
    · intro J _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro J _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
    · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
    · intro J hJ
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)]
  rw [hf_eq]
  refine Ideal.sum_mem _ fun j _ => ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Core theorem of Section 7: for homogeneous `f ∈ A_k`, if `B(U) > 2(p - 1)n - p + 2k`
    and `f ∉ (u₁, ..., uₙ)`, then `f * N(U) ≠ 0` in `A`. -/
theorem theorem2_general {K : Type*} [Field K] {m n p k : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (f : SqZeroAlg K m) (hf : f.IsHomog k)
    (hBU : 2 * (p - 1) * n + 2 * k < BU p (rowSpace (Matrix.of u)) + p)
    (hf_not_mem : f ∉ Ideal.span (Set.range fun j : Fin n => SqZeroAlg.linForm (u j))) :
    f * prodPow p u ≠ 0 := by
  let h : ℕ → ℤ := fun i => 2 * (k : ℤ) + ((p : ℤ) - 2) * (n : ℤ) + (p : ℤ) * (i : ℤ)
  -- Prove by induction on `i ≤ n` that `w_i` is not a boundary in `C_i`.
  have hstep : ∀ i ≤ n,
      ¬ IsBoundary p
        (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K i))
        (h i)
        (constElem i (prefixProd p u f i) (tailSet n i)) := by
    intro i
    induction i with
    | zero =>
      intro _ hbdry
      rw [prefixProd_zero] at hbdry
      exact hf_not_mem (mem_ideal_of_constElem_zero_boundary u f (h 0) hbdry)
    | succ i ih =>
      intro hi1
      have hi : i < n := hi1
      have hnot_i := ih (Nat.le_of_lt hi)
      have hcomm : ∀ x, ExtMod.mapExt (evalLastHom K i)
          (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K (i + 1)) x) =
          ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K i)
            (ExtMod.mapExt (evalLastHom K i) x) := by
        intro x
        have h1 := ExtMod.mapExt_koszulDiff (evalLastHom K i) p
          (fun j a => MvPolynomial.C (u j a)) (partialTau K (i + 1)) x
        simp only [evalLastHom_C, evalLastHom_partialTau] at h1
        exact h1
      have hvan : CohomVanishes p
          (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K (i + 1)))
          (h i) := by
        apply cohomVanishes_partialTau hp hp2 u hli (i + 1) hi1
        have hBUZ : (2 * (p - 1) * n + 2 * k : ℤ) < (BU p (rowSpace (Matrix.of u)) : ℤ) + (p : ℤ) := by
          have h1 : ((2 * (p - 1) * n + 2 * k : ℕ) : ℤ) < ((BU p (rowSpace (Matrix.of u)) + p : ℕ) : ℤ) := by
            exact_mod_cast hBU
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub hp.one_le] at h1
          simpa using h1
        have hsubZ : ((n - (i + 1) : ℕ) : ℤ) = (n : ℤ) - ((i : ℤ) + 1) := by
          rw [Nat.cast_sub hi1]; push_cast; ring
        rw [hsubZ]
        dsimp only [h]
        linarith
      have hz_wt : ExtMod.IsWeight p (h i)
          (constElem (i + 1) (prefixProd p u f i) (tailSet n i)) := by
        have hw := constElem_isWeight (p := p) (i + 1)
          (prefixProd_isHomog p k u hf (Nat.le_of_lt hi)) (tailSet n i)
        rw [tailSet_card (Nat.le_of_lt hi)] at hw
        have heq : 2 * ((k + i * (p - 1) : ℕ) : ℤ) + ((p : ℤ) - 2) * ((n - i : ℕ) : ℤ) = h i := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub (Nat.le_of_lt hi)]
          dsimp only [h]; push_cast; ring
        rwa [heq] at hw
      have hDz := koszulDiff_constElem_step hp u f hi
      have hnot_map : ¬ IsBoundary p
          (ExtMod.koszulDiff p (fun j a => MvPolynomial.C (u j a)) (partialTau K i))
          (h i)
          (ExtMod.mapExt (evalLastHom K i) (constElem (i + 1) (prefixProd p u f i) (tailSet n i))) := by
        rwa [mapExt_evalLastHom_constElem]
      have hnext := lemma3_connecting_inj
        (evalLastHom K i) (MvPolynomial.X (Fin.last i)) (evalLastHom_X_last K i)
        _ _ hcomm hvan hz_wt hDz hnot_map
      have hhi : h i + (p : ℤ) = h (i + 1) := by dsimp only [h]; push_cast; ring
      rwa [hhi] at hnext
  -- At `i = n`, `w_n` is not a boundary, hence nonzero, hence `f * prodPow p u ≠ 0`!
  have hwn_nb := hstep n le_rfl
  intro hprod0
  apply hwn_nb
  rw [prefixProd_full, hprod0]
  have hconst0 : constElem n (0 : SqZeroAlg K m) (tailSet n n) = 0 := by
    ext ⟨S, J⟩; simp [constElem]
  rw [hconst0]
  exact IsBoundary.zero

/-! ### Theorem 2 and "A further consequence" -/

/-- **Theorem 2** (p. 1 of the paper): Over a field `K` of odd prime characteristic `p`,
    if `u₁, ..., uₙ` are linearly independent linear forms spanning `U ≤ A₁` and
    `B(U) > 2(p - 1)n - p`, then `N(U) = ∏_{i=1}^n u_i^{p-1} ≠ 0` in `A`. -/
theorem theorem2_product_nonzero {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (hBU : 2 * (p - 1) * n < BU p (rowSpace (Matrix.of u)) + p) :
    prodPow p u ≠ 0 := by
  have h1_not_mem : (1 : SqZeroAlg K m) ∉
      Ideal.span (Set.range fun j : Fin n => SqZeroAlg.linForm (u j)) := by
    intro hmem
    -- Every element of `Ideal.span (range linForm)` has empty-set coefficient `0`.
    have hcoeff0 : ∀ a ∈ Ideal.span (Set.range fun j : Fin n => SqZeroAlg.linForm (u j)),
        a.coeff ∅ = 0 := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨j, rfl⟩
        exact SqZeroAlg.linForm_coeff_of_card_ne_one (u j) (by simp)
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro r x _ hx
        change (r * x).coeff ∅ = 0
        simp [SqZeroAlg.mul_coeff, hx]
    have h0 := hcoeff0 1 hmem
    simp at h0
  have hne := theorem2_general hp hp2 u hli 1 SqZeroAlg.IsHomog.one (by omega) h1_not_mem
  rwa [one_mul] at hne

/-- **Theorem 2 (equivalent support-condition form (1))**: If every nonzero subspace `W ≤ U`
    satisfies `|supp W| ≥ (2 dim W - 1)(p - 1)`, then `N(U) ≠ 0` in `A`. -/
theorem theorem2_product_nonzero_of_supp {K : Type*} [Field K] {m n p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (hsupp : ∀ W ≤ rowSpace (Matrix.of u), W ≠ ⊥ →
      (2 * Module.finrank K W - 1) * (p - 1) ≤ (subspaceSupp W).card) :
    prodPow p u ≠ 0 := by
  have hdim : Module.finrank K (rowSpace (Matrix.of u)) = n := by
    rw [show rowSpace (Matrix.of u) = Submodule.span K (Set.range u) from rfl,
        finrank_span_eq_card hli, Fintype.card_fin]
  have hBU := (BU_gt_iff (by omega : 2 ≤ p) (rowSpace (Matrix.of u))).mpr hsupp
  rw [hdim] at hBU
  exact theorem2_product_nonzero hp hp2 u hli hBU

/-- **A further consequence** (p. 6 of the paper): For homogeneous `f ∈ A_k`, if
    `B(U) > 2(p - 1)n - p + 2k`, then `f * N(U) = 0 ↔ f ∈ (u₁, ..., uₙ)`. -/
theorem theorem2_further_consequence {K : Type*} [Field K] {m n p k : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → K) (hli : LinearIndependent K u)
    (f : SqZeroAlg K m) (hf : f.IsHomog k)
    (hBU : 2 * (p - 1) * n + 2 * k < BU p (rowSpace (Matrix.of u)) + p) :
    f * prodPow p u = 0 ↔
      f ∈ Ideal.span (Set.range fun j : Fin n => SqZeroAlg.linForm (u j)) := by
  constructor
  · intro h0
    by_contra hnot
    exact theorem2_general hp hp2 u hli f hf hBU hnot h0
  · intro hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, rfl⟩
      unfold prodPow
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc,
          ← pow_succ', Nat.sub_add_cancel hp.one_le,
          SqZeroAlg.linForm_pow_char_eq_zero hp (u j), zero_mul]
    · rw [zero_mul]
    · intro x y _ _ hx hy; rw [add_mul, hx, hy, add_zero]
    · intro r x _ hx
      change (r * x) * prodPow p u = 0
      rw [mul_assoc, hx, mul_zero]

end Section7

end AdditiveBases
