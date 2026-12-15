module

/-
  AdditiveBases/Exterior.lean
  The finite free R-module `ExtMod R m n = Finset (Fin m) × Finset (Fin n) → R`
  representing `A_m(R) ⊗_R ⋀ R^n`, with:
  - Square-zero algebra action `mulA`
  - Left exterior multiplication `eps i` and contraction `iota i` satisfying the CAR
  - Commutator `[iota i ∘ iota j, ∑ v_k eps_k] = v_j iota_i - v_i iota_j`
  - Weight grading `h = 2|S| + (p - 2)|I|`
  - Weighted Koszul differential `koszulDiff p u τ` with `D^2 = 0`, weight shift `+p`,
    and base change along any ring homomorphism `φ : R →+* S`.
-/
public import AdditiveBases.SqZeroAlg

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace AdditiveBases

/-- The finite free `R`-module `A_m(R) ⊗_R ⋀ R^n`, indexed by pairs `(S, I)` of
    squarefree `A`-monomials `S ⊆ Fin m` and exterior basis subsets `I ⊆ Fin n`. -/
abbrev ExtMod (R : Type*) (m n : ℕ) := Finset (Fin m) × Finset (Fin n) → R

namespace ExtMod

section Basic

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Action of `a ∈ SqZeroAlg R m` on `ExtMod R m n`. -/
def mulA (a : SqZeroAlg R m) (x : ExtMod R m n) : ExtMod R m n :=
  fun p => ∑ J ∈ p.1.powerset, a.coeff J * x (p.1 \ J, p.2)

@[simp] lemma mulA_apply (a : SqZeroAlg R m) (x : ExtMod R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    mulA a x (S, I) = ∑ J ∈ S.powerset, a.coeff J * x (S \ J, I) := rfl

lemma mulA_zero_left (x : ExtMod R m n) : mulA (0 : SqZeroAlg R m) x = 0 := by
  ext ⟨S, I⟩; simp

lemma mulA_zero_right (a : SqZeroAlg R m) : mulA a (0 : ExtMod R m n) = 0 := by
  ext ⟨S, I⟩; simp

lemma mulA_one (x : ExtMod R m n) : mulA (1 : SqZeroAlg R m) x = x := by
  ext ⟨S, I⟩
  simp only [mulA_apply, SqZeroAlg.one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ; simp [hJ]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

lemma mulA_add_left (a b : SqZeroAlg R m) (x : ExtMod R m n) :
    mulA (a + b) x = mulA a x + mulA b x := by
  ext ⟨S, I⟩; simp [add_mul, Finset.sum_add_distrib]

lemma mulA_add_right (a : SqZeroAlg R m) (x y : ExtMod R m n) :
    mulA a (x + y) = mulA a x + mulA a y := by
  ext ⟨S, I⟩; simp [mul_add, Finset.sum_add_distrib]

lemma mulA_smul_left (r : R) (a : SqZeroAlg R m) (x : ExtMod R m n) :
    mulA (r • a) x = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_assoc]

lemma mulA_smul_right (a : SqZeroAlg R m) (r : R) (x : ExtMod R m n) :
    mulA a (r • x) = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_left_comm]

lemma mulA_mul (a b : SqZeroAlg R m) (x : ExtMod R m n) :
    mulA (a * b) x = mulA a (mulA b x) := by
  ext ⟨S, L⟩
  simp only [mulA_apply, SqZeroAlg.mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc ∑ y ∈ S.powerset, ∑ i ∈ y.powerset, a.coeff i * b.coeff (y \ i) * x (S \ y, L)
      = ∑ p ∈ S.powerset.sigma (fun y => y.powerset),
          a.coeff p.2 * b.coeff (p.1 \ p.2) * x (S \ p.1, L) :=
        Finset.sum_sigma' S.powerset (fun y => y.powerset)
          (fun y i => a.coeff i * b.coeff (y \ i) * x (S \ y, L))
    _ = ∑ q ∈ S.powerset.sigma (fun y => (S \ y).powerset),
          a.coeff q.1 * (b.coeff q.2 * x ((S \ q.1) \ q.2, L)) := by
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl I)⟩
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          exact Sigma.ext (Finset.union_sdiff_of_subset h.2) (heq_of_eq rfl)
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hdisj : Disjoint I K := Disjoint.mono_right h.2 disjoint_sdiff_self_right
          exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hsdiff : (S \ I) \ (J \ I) = S \ J := by
            ext k
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hkS, hkI⟩, hnot⟩
              exact ⟨hkS, fun hkJ => hnot ⟨hkJ, hkI⟩⟩
            · rintro ⟨hkS, hkJ⟩
              exact ⟨⟨hkS, fun hkI => hkJ (h.2 hkI)⟩, fun h' => hkJ h'.1⟩
          rw [hsdiff, mul_assoc]
    _ = ∑ y ∈ S.powerset, ∑ i ∈ (S \ y).powerset,
          a.coeff y * (b.coeff i * x ((S \ y) \ i, L)) :=
        (Finset.sum_sigma' S.powerset (fun y => (S \ y).powerset)
          (fun y i => a.coeff y * (b.coeff i * x ((S \ y) \ i, L)))).symm

/-- `mulA a` as an `R`-linear endomorphism of `ExtMod R m n`. -/
def mulALin (a : SqZeroAlg R m) : ExtMod R m n →ₗ[R] ExtMod R m n where
  toFun := mulA a
  map_add' := mulA_add_right a
  map_smul' := mulA_smul_right a

@[simp] lemma mulALin_apply (a : SqZeroAlg R m) (x : ExtMod R m n) :
    mulALin a x = mulA a x := rfl

/-! ### Exterior sign and canonical anticommutation operators -/

/-- Sign `(-1)^{|{k ∈ I : k < i}|}` for inserting/erasing `i` into/from `I`. -/
def extSign (i : Fin n) (I : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ (I.filter (· < i)).card

lemma extSign_sq (i : Fin n) (I : Finset (Fin n)) : extSign i I * extSign i I = 1 := by
  simp [extSign, ← pow_add, ← two_mul, pow_mul]

lemma extSign_insert_self (i : Fin n) (I : Finset (Fin n)) :
    extSign i (insert i I) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩

lemma extSign_erase_self (i : Fin n) (I : Finset (Fin n)) :
    extSign i (I.erase i) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt hlt, hk⟩, hlt⟩

lemma extSign_insert_lt {i j : Fin n} (hij : i < j) (I : Finset (Fin n)) :
    extSign i (insert j I) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd (lt_trans hij hlt) (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩

lemma extSign_insert_gt {i j : Fin n} (hji : j < i) {I : Finset (Fin n)} (hj : j ∉ I) :
    extSign i (insert j I) = -extSign i I := by
  unfold extSign
  have hfilt : (insert j I).filter (· < i) = insert j (I.filter (· < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hlt⟩
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨Or.inl rfl, hji⟩
      · exact ⟨Or.inr hk, hlt⟩
  have hnot : j ∉ I.filter (· < i) := fun h => hj (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

lemma extSign_erase_lt {i j : Fin n} (hij : i < j) (I : Finset (Fin n)) :
    extSign i (I.erase j) = extSign i I := by
  unfold extSign
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt hij), hk⟩, hlt⟩

lemma extSign_erase_gt {i j : Fin n} (hji : j < i) {I : Finset (Fin n)} (hj : j ∈ I) :
    extSign i (I.erase j) = -extSign i I := by
  have h1 := extSign_insert_gt hji (Finset.notMem_erase j I)
  rw [Finset.insert_erase hj] at h1
  omega

/-- Left exterior multiplication `ε_i` on `ExtMod R m n`. -/
def eps (i : Fin n) : ExtMod R m n →ₗ[R] ExtMod R m n where
  toFun x p := if i ∈ p.2 then (extSign i p.2 : R) * x (p.1, p.2.erase i) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Contraction `ι_i` with the dual basis vector on `ExtMod R m n`. -/
def iota (i : Fin n) : ExtMod R m n →ₗ[R] ExtMod R m n where
  toFun x p := if i ∉ p.2 then (extSign i p.2 : R) * x (p.1, insert i p.2) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] lemma eps_apply (i : Fin n) (x : ExtMod R m n) (S : Finset (Fin m)) (I : Finset (Fin n)) :
    eps i x (S, I) = if i ∈ I then (extSign i I : R) * x (S, I.erase i) else 0 := rfl

@[simp] lemma iota_apply (i : Fin n) (x : ExtMod R m n) (S : Finset (Fin m)) (I : Finset (Fin n)) :
    iota i x (S, I) = if i ∉ I then (extSign i I : R) * x (S, insert i I) else 0 := rfl

lemma eps_mulA (i : Fin n) (a : SqZeroAlg R m) (x : ExtMod R m n) :
    eps i (mulA a x) = mulA a (eps i x) := by
  ext ⟨S, I⟩
  simp only [eps_apply, mulA_apply]
  split_ifs with hi
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp

lemma iota_mulA (i : Fin n) (a : SqZeroAlg R m) (x : ExtMod R m n) :
    iota i (mulA a x) = mulA a (iota i x) := by
  ext ⟨S, I⟩
  simp only [iota_apply, mulA_apply]
  by_cases hi : i ∉ I
  · simp only [ite_eq_left hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp [hi]

lemma eps_self (i : Fin n) (x : ExtMod R m n) : eps i (eps i x) = 0 := by
  ext ⟨S, I⟩; simp

lemma iota_self (i : Fin n) (x : ExtMod R m n) : iota i (iota i x) = 0 := by
  ext ⟨S, I⟩; simp

lemma eps_anticomm (i j : Fin n) (x : ExtMod R m n) :
    eps i (eps j x) + eps j (eps i x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, eps_apply]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      have hi' : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
      rw [ite_eq_left hi, ite_eq_left hj', ite_eq_left hj, ite_eq_left hi',
          extSign_erase_gt hij hi, extSign_erase_lt hij I, Finset.erase_right_comm]
      push_cast; ring
    · simp
    · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hj⟩
      have hi' : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne_of_gt hji, hi⟩
      rw [ite_eq_left hi, ite_eq_left hj', ite_eq_left hj, ite_eq_left hi',
          extSign_erase_lt hji I, extSign_erase_gt hji hj, Finset.erase_right_comm]
      push_cast; ring
  · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    simp [hi, hj, hj']
  · have hi' : i ∉ I.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp [hi, hj, hi']
  · simp [hi, hj]

lemma iota_anticomm (i j : Fin n) (x : ExtMod R m n) :
    iota i (iota j x) + iota j (iota i x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, iota_apply]
  by_cases hi : i ∉ I <;> by_cases hj : j ∉ I
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hj' : j ∉ insert i I := by simp [ne_of_gt hij, hj]
      have hi' : i ∉ insert j I := by simp [ne_of_lt hij, hi]
      rw [ite_eq_left hi, ite_eq_left hj', ite_eq_left hj, ite_eq_left hi',
          extSign_insert_gt hij hi, extSign_insert_lt hij I, Finset.insert_comm]
      push_cast; ring
    · simp
    · have hj' : j ∉ insert i I := by simp [ne_of_lt hji, hj]
      have hi' : i ∉ insert j I := by simp [ne_of_gt hji, hi]
      rw [ite_eq_left hi, ite_eq_left hj', ite_eq_left hj, ite_eq_left hi',
          extSign_insert_lt hji I, extSign_insert_gt hji hj, Finset.insert_comm]
      push_cast; ring
  · push Not at hj
    have hj' : j ∈ insert i I := Finset.mem_insert_of_mem hj
    simp [hi, hj, hj']
  · push Not at hi
    have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
    simp [hi, hj, hi']
  · simp [hi, hj]

lemma eps_iota_anticomm (i j : Fin n) (x : ExtMod R m n) :
    eps i (iota j x) + iota j (eps i x) = if i = j then x else 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, eps_apply, iota_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right (ne_of_lt hij), Pi.zero_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∉ I
    · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
      have hcomm : insert j (I.erase i) = (insert j I).erase i := by
        rw [Finset.erase_insert_of_ne (ne_of_gt hij)]
      rw [ite_eq_left hi, ite_eq_left hj', ite_eq_left hj, ite_eq_left hi', hcomm,
          extSign_erase_gt hij hi, extSign_insert_lt hij I]
      push_cast; ring
    · push Not at hj
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∉ insert j I := by simp [ne_of_lt hij, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]
  · rw [ite_eq_left rfl]
    by_cases hi : i ∈ I
    · have hnot : i ∉ I.erase i := Finset.notMem_erase i I
      rw [ite_eq_left hi, ite_eq_left hnot, ite_eq_right (not_not.mpr hi), add_zero,
          extSign_erase_self, Finset.insert_erase hi, ← mul_assoc]
      have hsq : ((extSign i I : R) * (extSign i I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
    · have hmem : i ∈ insert i I := Finset.mem_insert_self i I
      rw [ite_eq_right hi, ite_eq_left hi, ite_eq_left hmem, zero_add,
          extSign_insert_self, Finset.erase_insert hi, ← mul_assoc]
      have hsq : ((extSign i I : R) * (extSign i I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
  · rw [ite_eq_right (ne_of_gt hji), Pi.zero_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∉ I
    · have hj' : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi' : i ∈ insert j I := Finset.mem_insert_of_mem hi
      have hcomm : insert j (I.erase i) = (insert j I).erase i := by
        rw [Finset.erase_insert_of_ne (ne_of_lt hji)]
      rw [ite_eq_left hi, ite_eq_left hj', ite_eq_left hj, ite_eq_left hi', hcomm,
          extSign_erase_lt hji I, extSign_insert_gt hji hj]
      push_cast; ring
    · push Not at hj
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∉ insert j I := by simp [ne_of_gt hji, hi]
      simp [hi, hj, hi']
    · simp [hi, hj]

/-- Commutator identity used in Lemma 6: `[ι_i ι_j, ε_k] = δ_{jk} ι_i - δ_{ik} ι_j`. -/
lemma comm_iota_iota_eps (i j k : Fin n) (x : ExtMod R m n) :
    iota i (iota j (eps k x)) - eps k (iota i (iota j x)) =
      (if j = k then iota i x else 0) - (if i = k then iota j x else 0) := by
  have h1 : iota j (eps k x) = (if k = j then x else 0) - eps k (iota j x) :=
    eq_sub_of_add_eq' (eps_iota_anticomm k j x)
  have h2 : iota i (eps k (iota j x)) =
      (if k = i then iota j x else 0) - eps k (iota i (iota j x)) :=
    eq_sub_of_add_eq' (eps_iota_anticomm k i (iota j x))
  rw [h1, map_sub, h2]
  have hjk : (k = j) ↔ (j = k) := eq_comm
  have hik : (k = i) ↔ (i = k) := eq_comm
  by_cases h1' : j = k <;> by_cases h2' : i = k
  · simp [h1', h2']
  · have h2'' : ¬ k = i := fun h => h2' h.symm
    simp [h1', h2', h2'']
  · have h1'' : ¬ k = j := fun h => h1' h.symm
    simp [h1', h1'', h2']
  · have h1'' : ¬ k = j := fun h => h1' h.symm
    have h2'' : ¬ k = i := fun h => h2' h.symm
    simp [h1', h1'', h2', h2'']

/-! ### Weight grading and weighted Koszul differential -/

/-- Weight `h = 2|S| + (p - 2)|I|` of a basis element `(S, I)`. -/
def elemWeight (p : ℕ) (S : Finset (Fin m)) (I : Finset (Fin n)) : ℤ :=
  2 * (S.card : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ)

/-- An element of `ExtMod R m n` is homogeneous of weight `h`. -/
def IsWeight (p : ℕ) (h : ℤ) (x : ExtMod R m n) : Prop :=
  ∀ S I, elemWeight p S I ≠ h → x (S, I) = 0

/-- Projection onto weight `h`. -/
def weightProj (p : ℕ) (h : ℤ) : ExtMod R m n →ₗ[R] ExtMod R m n where
  toFun x q := if elemWeight p q.1 q.2 = h then x q else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] lemma weightProj_apply (p : ℕ) (h : ℤ) (x : ExtMod R m n)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    weightProj p h x (S, I) = if elemWeight p S I = h then x (S, I) else 0 := rfl

lemma isWeight_weightProj (p : ℕ) (h : ℤ) (x : ExtMod R m n) :
    IsWeight p h (weightProj p h x) := fun S I hne => by simp [hne]

lemma IsWeight.weightProj_eq {p : ℕ} {h : ℤ} {x : ExtMod R m n} (hx : IsWeight p h x) :
    weightProj p h x = x := by
  ext ⟨S, I⟩
  by_cases h' : elemWeight p S I = h
  · simp [h']
  · simp [h', hx S I h']

lemma IsWeight.zero (p : ℕ) (h : ℤ) : IsWeight p h (0 : ExtMod R m n) := fun _ _ _ => rfl
lemma IsWeight.add {p h} {x y : ExtMod R m n} (hx : IsWeight p h x) (hy : IsWeight p h y) :
    IsWeight p h (x + y) := fun S I hne => by simp [hx S I hne, hy S I hne]
lemma IsWeight.neg {p h} {x : ExtMod R m n} (hx : IsWeight p h x) :
    IsWeight p h (-x) := fun S I hne => by simp [hx S I hne]
lemma IsWeight.sub {p h} {x y : ExtMod R m n} (hx : IsWeight p h x) (hy : IsWeight p h y) :
    IsWeight p h (x - y) := fun S I hne => by simp [hx S I hne, hy S I hne]
lemma IsWeight.smul {p h} (r : R) {x : ExtMod R m n} (hx : IsWeight p h x) :
    IsWeight p h (r • x) := fun S I hne => by simp [hx S I hne]

lemma IsWeight.sum {ι : Type*} {p h} (s : Finset ι) (f : ι → ExtMod R m n)
    (hf : ∀ i ∈ s, IsWeight p h (f i)) : IsWeight p h (∑ i ∈ s, f i) := by
  intro S I hne
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S I hne

lemma IsWeight.mulA {p e : ℕ} {h : ℤ} {a : SqZeroAlg R m} {x : ExtMod R m n}
    (ha : a.IsHomog e) (hx : IsWeight p h x) :
    IsWeight p (h + 2 * (e : ℤ)) (mulA a x) := by
  intro S I hne
  rw [mulA_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  by_cases hJe : J.card = e
  · have hsub := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hne' : elemWeight p (S \ J) I ≠ h := by
      unfold elemWeight at hne ⊢
      omega
    rw [hx (S \ J) I hne', mul_zero]
  · rw [ha J hJe, zero_mul]

lemma IsWeight.eps {p : ℕ} {h : ℤ} (i : Fin n) {x : ExtMod R m n} (hx : IsWeight p h x) :
    IsWeight p (h + ((p : ℤ) - 2)) (eps i x) := by
  intro S I hne
  rw [eps_apply]
  split_ifs with hi
  · have hcard : ((I.erase i).card : ℤ) + 1 = (I.card : ℤ) := by
      have := Finset.card_erase_add_one hi
      omega
    have hne' : elemWeight p S (I.erase i) ≠ h := by
      unfold elemWeight at hne ⊢
      intro heq
      apply hne
      rw [← hcard, ← heq]
      ring
    rw [hx S (I.erase i) hne', mul_zero]
  · rfl

lemma IsWeight.iota {p : ℕ} {h : ℤ} (i : Fin n) {x : ExtMod R m n} (hx : IsWeight p h x) :
    IsWeight p (h - ((p : ℤ) - 2)) (iota i x) := by
  intro S I hne
  rw [iota_apply]
  by_cases hi : i ∉ I
  · rw [ite_eq_left hi]
    have hcard : ((insert i I).card : ℤ) = (I.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    have hne' : elemWeight p S (insert i I) ≠ h := by
      unfold elemWeight at hne ⊢
      intro heq
      apply hne
      rw [hcard] at heq
      rw [← heq]
      ring
    rw [hx S (insert i I) hne', mul_zero]
  · rw [ite_eq_right hi]

/-- Weighted Koszul differential `D = ∑_i (u_i ε_i + τ_i u_i^{p-1} ι_i)` on `ExtMod R m n`. -/
def koszulDiff (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) :
    ExtMod R m n →ₗ[R] ExtMod R m n :=
  ∑ i : Fin n,
    (mulALin (SqZeroAlg.linForm (u i)) ∘ₗ eps i +
     (τ i) • (mulALin ((SqZeroAlg.linForm (u i)) ^ (p - 1)) ∘ₗ iota i))

lemma koszulDiff_apply (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (x : ExtMod R m n) :
    koszulDiff p u τ x =
      ∑ i : Fin n,
        (mulA (SqZeroAlg.linForm (u i)) (eps i x) +
         τ i • mulA ((SqZeroAlg.linForm (u i)) ^ (p - 1)) (iota i x)) := by
  simp [koszulDiff, LinearMap.sum_apply]

/-- `D` raises weight by `p` (for `p ≥ 1`). -/
lemma koszulDiff_isWeight {p : ℕ} (hp : 1 ≤ p) (u : Fin n → Fin m → R) (τ : Fin n → R)
    {h : ℤ} {x : ExtMod R m n} (hx : IsWeight p h x) :
    IsWeight p (h + (p : ℤ)) (koszulDiff p u τ x) := by
  rw [koszulDiff_apply]
  refine IsWeight.sum Finset.univ _ fun i _ => IsWeight.add ?_ ?_
  · have h1 := (hx.eps i).mulA (SqZeroAlg.IsHomog.linForm (u i))
    have heq : h + ((p : ℤ) - 2) + 2 * (1 : ℕ) = h + (p : ℤ) := by push_cast; ring
    rwa [heq] at h1
  · have h2 := (hx.iota i).mulA ((SqZeroAlg.IsHomog.linForm (u i)).pow (p - 1))
    have h2' := h2.smul (τ i)
    have heq : h - ((p : ℤ) - 2) + 2 * (((p - 1) * 1 : ℕ) : ℤ) = h + (p : ℤ) := by
      rw [mul_one, Nat.cast_sub hp]; push_cast; ring
    rwa [heq] at h2'

/-- `D^2 = 0` in characteristic `p` (since `u_i^p = 0`). -/
lemma koszulDiff_sq {p : ℕ} [CharP R p] (hp : p.Prime)
    (u : Fin n → Fin m → R) (τ : Fin n → R) (x : ExtMod R m n) :
    koszulDiff p u τ (koszulDiff p u τ x) = 0 := by
  let a : Fin n → SqZeroAlg R m := fun i => SqZeroAlg.linForm (u i)
  let b : Fin n → SqZeroAlg R m := fun i => τ i • (a i ^ (p - 1))
  let Dε : ExtMod R m n →ₗ[R] ExtMod R m n := ∑ i : Fin n, mulALin (a i) ∘ₗ eps i
  let Dι : ExtMod R m n →ₗ[R] ExtMod R m n := ∑ i : Fin n, mulALin (b i) ∘ₗ iota i
  have hD : koszulDiff p u τ = Dε + Dι := by
    ext x q
    simp only [koszulDiff, Dε, Dι, b, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, mulALin_apply, mulA_smul_left,
      Finset.sum_add_distrib]
    rfl
  -- Helper: `Dε² = 0`
  have hε2 : ∀ y : ExtMod R m n, Dε (Dε y) = 0 := by
    intro y
    have hsum : Dε (Dε y) = ∑ q : Fin n × Fin n, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dε, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mulALin_apply, eps_mulA, ← mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij; rw [eps_self, mulA_zero_right]
    have hgt : ∑ q ∈ gtSet, mulA (a q.1 * a q.2) (eps q.1 (eps q.2 y)) =
        ∑ q ∈ ltSet, mulA (a q.1 * a q.2) (eps q.2 (eps q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (a i) (a j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← mulA_add_right, eps_anticomm, mulA_zero_right]
  -- Helper: `Dι² = 0`
  have hι2 : ∀ y : ExtMod R m n, Dι (Dι y) = 0 := by
    intro y
    have hsum : Dι (Dι y) = ∑ q : Fin n × Fin n, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mulALin_apply, iota_mulA, ← mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij; rw [iota_self, mulA_zero_right]
    have hgt : ∑ q ∈ gtSet, mulA (b q.1 * b q.2) (iota q.1 (iota q.2 y)) =
        ∑ q ∈ ltSet, mulA (b q.1 * b q.2) (iota q.2 (iota q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (b i) (b j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← mulA_add_right, iota_anticomm, mulA_zero_right]
  -- Cross term: `Dε Dι + Dι Dε = ∑_i (a_i * b_i) = ∑_i τ_i u_i^p = 0`!
  have hcross : Dε (Dι x) + Dι (Dε x) = 0 := by
    have h1 : Dε (Dι x) = ∑ i : Fin n, ∑ j : Fin n, mulA (a i * b j) (eps i (iota j x)) := by
      simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mulALin_apply, eps_mulA, ← mulA_mul]
    have h2 : Dι (Dε x) = ∑ i : Fin n, ∑ j : Fin n, mulA (a i * b j) (iota j (eps i x)) := by
      have h2' : Dι (Dε x) = ∑ j : Fin n, ∑ i : Fin n, mulA (b j * a i) (iota j (eps i x)) := by
        simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mulALin_apply, iota_mulA, ← mulA_mul]
      rw [h2', Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (b j) (a i)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← mulA_add_right, eps_iota_anticomm]
    split_ifs with hij
    · subst hij
      have hpow0 : a i * b i = 0 := by
        dsimp only [a, b]
        rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le,
            SqZeroAlg.linForm_pow_char_eq_zero hp (u i), smul_zero]
      rw [hpow0, mulA_zero_left]
    · rw [mulA_zero_right]
  rw [hD]
  simp only [LinearMap.add_apply, map_add, hε2, hι2, zero_add, add_zero]
  rw [add_comm]
  exact hcross

/-! ### Base change along a ring homomorphism `φ : R →+* S` -/

/-- Entrywise base change `ExtMod R m n → ExtMod S m n` along `φ : R →+* S`. -/
def mapExt {S : Type*} [CommRing S] (φ : R →+* S) (x : ExtMod R m n) : ExtMod S m n :=
  fun q => φ (x q)

@[simp] lemma mapExt_apply {S : Type*} [CommRing S] (φ : R →+* S)
    (x : ExtMod R m n) (q : Finset (Fin m) × Finset (Fin n)) :
    mapExt φ x q = φ (x q) := rfl

lemma mapExt_zero {S : Type*} [CommRing S] (φ : R →+* S) :
    mapExt φ (0 : ExtMod R m n) = 0 := by ext q; simp

lemma mapExt_add {S : Type*} [CommRing S] (φ : R →+* S) (x y : ExtMod R m n) :
    mapExt φ (x + y) = mapExt φ x + mapExt φ y := by ext q; simp

lemma mapExt_sub {S : Type*} [CommRing S] (φ : R →+* S) (x y : ExtMod R m n) :
    mapExt φ (x - y) = mapExt φ x - mapExt φ y := by ext q; simp

lemma mapExt_smul {S : Type*} [CommRing S] (φ : R →+* S) (r : R) (x : ExtMod R m n) :
    mapExt φ (r • x) = φ r • mapExt φ x := by ext q; simp

lemma mapExt_mulA {S : Type*} [CommRing S] (φ : R →+* S)
    (a : SqZeroAlg R m) (x : ExtMod R m n) :
    mapExt φ (mulA a x) = mulA (SqZeroAlg.map φ a) (mapExt φ x) := by
  ext ⟨I, J⟩; simp [map_sum, map_mul]

lemma mapExt_eps {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin n) (x : ExtMod R m n) :
    mapExt φ (eps i x) = eps i (mapExt φ x) := by
  ext ⟨I, J⟩; simp only [mapExt_apply, eps_apply]; split_ifs <;> simp

lemma mapExt_iota {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin n) (x : ExtMod R m n) :
    mapExt φ (iota i x) = iota i (mapExt φ x) := by
  ext ⟨I, J⟩; simp only [mapExt_apply, iota_apply]; split_ifs <;> simp

lemma mapExt_isWeight {S : Type*} [CommRing S] (φ : R →+* S) {p : ℕ} {h : ℤ}
    {x : ExtMod R m n} (hx : IsWeight p h x) :
    IsWeight p h (mapExt φ x) := fun I J hne => by simp [hx I J hne]

lemma mapExt_koszulDiff {S : Type*} [CommRing S] (φ : R →+* S)
    (p : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (x : ExtMod R m n) :
    mapExt φ (koszulDiff p u τ x) =
      koszulDiff p (fun i a => φ (u i a)) (fun i => φ (τ i)) (mapExt φ x) := by
  rw [koszulDiff_apply, koszulDiff_apply]
  ext ⟨I, J⟩
  simp only [mapExt_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_add, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrFun (mapExt_mulA φ (SqZeroAlg.linForm (u i)) (eps i x)) (I, J)
  have h2 := congrFun (mapExt_mulA φ ((SqZeroAlg.linForm (u i)) ^ (p - 1)) (iota i x)) (I, J)
  simp only [mapExt_apply, mapExt_eps, mapExt_iota, SqZeroAlg.map_linForm, map_pow] at h1 h2
  rw [h1, h2]

end Basic

end ExtMod

/-! ### Cycle/boundary cohomology predicates on `ExtMod` -/

section CohomologyDefs

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- A weight-`h` cycle for a differential `D` on `ExtMod R m n`. -/
def IsCycle (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ) (x : ExtMod R m n) : Prop :=
  ExtMod.IsWeight p h x ∧ D x = 0

/-- A weight-`h` boundary for a differential `D` of weight shift `+p` on `ExtMod R m n`. -/
def IsBoundary (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ) (x : ExtMod R m n) : Prop :=
  ∃ y : ExtMod R m n, ExtMod.IsWeight p (h - (p : ℤ)) y ∧ D y = x

/-- Cohomology of `D` vanishes in weight `h`: every weight-`h` cycle is a boundary. -/
def CohomVanishes (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ) : Prop :=
  ∀ x : ExtMod R m n, IsCycle p D h x → IsBoundary p D h x

/-- Cohomology of `D` is nonzero in weight `h`. -/
def HasNonzeroCohom (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ) : Prop :=
  ∃ x : ExtMod R m n, IsCycle p D h x ∧ ¬ IsBoundary p D h x

lemma not_cohomVanishes_iff (p : ℕ) (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ) :
    ¬ CohomVanishes p D h ↔ HasNonzeroCohom p D h := by
  unfold CohomVanishes HasNonzeroCohom
  push Not
  rfl

end CohomologyDefs

end AdditiveBases
