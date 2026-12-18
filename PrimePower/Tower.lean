module

/-
  PrimePower/Tower.lean
  Section 3 of "Additive bases for all finite abelian p-groups via iterated weighted Koszul complexes":
  - `def:tower`: The `(k + 1)`-layer weighted Koszul tower `TowerMod R m (k + 1) N`,
    weights `towerWeight` and `jTowerWeight` (uniformly for all primes `p ≥ 2`, including `p = 2`),
    CAR identities, `genTowerDiff`, `towerDiff`, `towerDiff_sq`, `towerDiff_isWeight`, `mapTower_towerDiff`.
  - Cohomology predicates (`IsTCycle`, `IsTBoundary`, `TCohomVanishes`, `THasNonzeroCohom`, `tCohomAnn`),
    second grading `IsTGDeg` / `tGProj`, field-extension transfer (`tHasNonzeroCohom_field_ext`,
    `tCohomVanishes_field_ext`), abstract Cut Lemma (`lem:cut`(a)), `evalDropHom` lifts,
    and prime-fiber theorem `tower_prime_fiber` (`lem:cut`(b) via `BoundedFreeComplex` + `lemma4_local`).
  - `lem:transfer`: Zero-shift bigrading transfer (`zero_shift_transfer_a`, `zero_shift_transfer_b`,
    `zero_shift_transfer_c`) and `top_layer_cocycle_not_boundary`.
-/
public import PrimePower.DividedPower
public import AdditiveBases.Cohomology
public import AdditiveBases.FirstWeight

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases.PrimePower

/-! ### Section 1: Tower index, `TowerMod`, CAR operators, and weights -/

section TowerIndex

/-- Index `(r, i)` of an exterior generator in a `k`-layer tower with layer dimensions `N : Fin k → ℕ`. -/
abbrev LayerIdx (k : ℕ) (N : Fin k → ℕ) := Σ r : Fin k, Fin (N r)

def layerIdxToLex {k : ℕ} {N : Fin k → ℕ} (e : LayerIdx k N) : Lex (Fin k × ℕ) :=
  toLex (e.1, (e.2 : ℕ))

lemma layerIdxToLex_injective {k : ℕ} {N : Fin k → ℕ} :
    Function.Injective (layerIdxToLex (k := k) (N := N)) := by
  intro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ h
  have h' := congrArg ofLex h
  have hr : r₁ = r₂ := congrArg Prod.fst h'
  subst hr
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := congrArg Prod.snd h'
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))

instance instLinearOrderLayerIdx (k : ℕ) (N : Fin k → ℕ) : LinearOrder (LayerIdx k N) :=
  LinearOrder.lift' layerIdxToLex layerIdxToLex_injective

lemma layerIdx_lt_iff {k : ℕ} {N : Fin k → ℕ} (a b : LayerIdx k N) :
    a < b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < (b.2 : ℕ)) := by
  change layerIdxToLex a < layerIdxToLex b ↔ _
  simp [layerIdxToLex, Prod.Lex.lt_iff]

end TowerIndex

/-- The `(k)`-layer tower module `A_m(R) ⊗_R ⋀(e_i^{(r)})` over a commutative ring `R`. -/
abbrev TowerMod (R : Type*) (m k : ℕ) (N : Fin k → ℕ) :=
  Finset (Fin m) × Finset (LayerIdx k N) → R

namespace TowerMod

section Basic

variable {R : Type*} [CommRing R] {m k : ℕ} {N : Fin k → ℕ}

/-- Action of `a ∈ SqZeroAlg R m` on `TowerMod R m k N`. -/
def mulA (a : SqZeroAlg R m) (x : TowerMod R m k N) : TowerMod R m k N :=
  fun q => ∑ J ∈ q.1.powerset, a.coeff J * x (q.1 \ J, q.2)

@[simp] lemma mulA_apply (a : SqZeroAlg R m) (x : TowerMod R m k N)
    (S : Finset (Fin m)) (I : Finset (LayerIdx k N)) :
    mulA a x (S, I) = ∑ J ∈ S.powerset, a.coeff J * x (S \ J, I) := rfl

lemma mulA_zero_left (x : TowerMod R m k N) : mulA (0 : SqZeroAlg R m) x = 0 := by
  ext ⟨S, I⟩; simp

lemma mulA_zero_right (a : SqZeroAlg R m) : mulA a (0 : TowerMod R m k N) = 0 := by
  ext ⟨S, I⟩; simp

lemma mulA_one (x : TowerMod R m k N) : mulA (1 : SqZeroAlg R m) x = x := by
  ext ⟨S, I⟩
  simp only [mulA_apply, SqZeroAlg.one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ; simp [hJ]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

lemma mulA_add_left (a b : SqZeroAlg R m) (x : TowerMod R m k N) :
    mulA (a + b) x = mulA a x + mulA b x := by
  ext ⟨S, I⟩; simp [add_mul, Finset.sum_add_distrib]

lemma mulA_add_right (a : SqZeroAlg R m) (x y : TowerMod R m k N) :
    mulA a (x + y) = mulA a x + mulA a y := by
  ext ⟨S, I⟩; simp [mul_add, Finset.sum_add_distrib]

lemma mulA_smul_left (r : R) (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    mulA (r • a) x = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_assoc]

lemma mulA_smul_right (a : SqZeroAlg R m) (r : R) (x : TowerMod R m k N) :
    mulA a (r • x) = r • mulA a x := by
  ext ⟨S, I⟩; simp [Finset.mul_sum, mul_left_comm]

lemma mulA_mul (a b : SqZeroAlg R m) (x : TowerMod R m k N) :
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
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) =>
            (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) =>
            (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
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
            ext k'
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

/-- `mulA a` as an `R`-linear endomorphism of `TowerMod R m k N`. -/
def mulALin (a : SqZeroAlg R m) : TowerMod R m k N →ₗ[R] TowerMod R m k N where
  toFun := mulA a
  map_add' := mulA_add_right a
  map_smul' := mulA_smul_right a

@[simp] lemma mulALin_apply (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    mulALin a x = mulA a x := rfl

/-! ### Exterior sign and canonical anticommutation operators -/

/-- Sign `(-1)^{|{e' ∈ I : e' < e}|}` for inserting/erasing `e` into/from `I`. -/
def extSign (e : LayerIdx k N) (I : Finset (LayerIdx k N)) : ℤ :=
  (-1 : ℤ) ^ (I.filter (· < e)).card

lemma extSign_sq (e : LayerIdx k N) (I : Finset (LayerIdx k N)) :
    extSign e I * extSign e I = 1 := by
  simp [extSign, ← pow_add, ← two_mul, pow_mul]

lemma extSign_insert_self (e : LayerIdx k N) (I : Finset (LayerIdx k N)) :
    extSign e (insert e I) = extSign e I := by
  unfold extSign
  congr 2
  ext k'
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩

lemma extSign_erase_self (e : LayerIdx k N) (I : Finset (LayerIdx k N)) :
    extSign e (I.erase e) = extSign e I := by
  unfold extSign
  congr 2
  ext k'
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt hlt, hk⟩, hlt⟩

lemma extSign_insert_lt {e₁ e₂ : LayerIdx k N} (h12 : e₁ < e₂) (I : Finset (LayerIdx k N)) :
    extSign e₁ (insert e₂ I) = extSign e₁ I := by
  unfold extSign
  congr 2
  ext k'
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hk, hlt⟩
    · exact absurd (lt_trans h12 hlt) (lt_irrefl _)
    · exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩
    exact ⟨Or.inr hk, hlt⟩

lemma extSign_insert_gt {e₁ e₂ : LayerIdx k N} (h21 : e₂ < e₁)
    {I : Finset (LayerIdx k N)} (he₂ : e₂ ∉ I) :
    extSign e₁ (insert e₂ I) = -extSign e₁ I := by
  unfold extSign
  have hfilt : (insert e₂ I).filter (· < e₁) = insert e₂ (I.filter (· < e₁)) := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hk, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hlt⟩
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨Or.inl rfl, h21⟩
      · exact ⟨Or.inr hk, hlt⟩
  have hnot : e₂ ∉ I.filter (· < e₁) := fun h => he₂ (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

lemma extSign_erase_lt {e₁ e₂ : LayerIdx k N} (h12 : e₁ < e₂) (I : Finset (LayerIdx k N)) :
    extSign e₁ (I.erase e₂) = extSign e₁ I := by
  unfold extSign
  congr 2
  ext k'
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hk⟩, hlt⟩; exact ⟨hk, hlt⟩
  · rintro ⟨hk, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt h12), hk⟩, hlt⟩

lemma extSign_erase_gt {e₁ e₂ : LayerIdx k N} (h21 : e₂ < e₁)
    {I : Finset (LayerIdx k N)} (he₂ : e₂ ∈ I) :
    extSign e₁ (I.erase e₂) = -extSign e₁ I := by
  have h1 := extSign_insert_gt h21 (Finset.notMem_erase e₂ I)
  rw [Finset.insert_erase he₂] at h1
  omega

/-- Left exterior multiplication `ε_e` on `TowerMod R m k N`. -/
def eps (e : LayerIdx k N) : TowerMod R m k N →ₗ[R] TowerMod R m k N where
  toFun x q := if e ∈ q.2 then (extSign e q.2 : R) * x (q.1, q.2.erase e) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Contraction `ι_e` with the dual basis vector on `TowerMod R m k N`. -/
def iota (e : LayerIdx k N) : TowerMod R m k N →ₗ[R] TowerMod R m k N where
  toFun x q := if e ∉ q.2 then (extSign e q.2 : R) * x (q.1, insert e q.2) else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] lemma eps_apply (e : LayerIdx k N) (x : TowerMod R m k N)
    (S : Finset (Fin m)) (I : Finset (LayerIdx k N)) :
    eps e x (S, I) = if e ∈ I then (extSign e I : R) * x (S, I.erase e) else 0 := rfl

@[simp] lemma iota_apply (e : LayerIdx k N) (x : TowerMod R m k N)
    (S : Finset (Fin m)) (I : Finset (LayerIdx k N)) :
    iota e x (S, I) = if e ∉ I then (extSign e I : R) * x (S, insert e I) else 0 := rfl

lemma eps_mulA (e : LayerIdx k N) (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    eps e (mulA a x) = mulA a (eps e x) := by
  ext ⟨S, I⟩
  simp only [eps_apply, mulA_apply]
  split_ifs with he
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp

lemma iota_mulA (e : LayerIdx k N) (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    iota e (mulA a x) = mulA a (iota e x) := by
  ext ⟨S, I⟩
  simp only [iota_apply, mulA_apply]
  by_cases he : e ∉ I
  · simp only [ite_eq_left he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  · simp [he]

lemma eps_self (e : LayerIdx k N) (x : TowerMod R m k N) : eps e (eps e x) = 0 := by
  ext ⟨S, I⟩; simp

lemma iota_self (e : LayerIdx k N) (x : TowerMod R m k N) : iota e (iota e x) = 0 := by
  ext ⟨S, I⟩; simp

lemma eps_anticomm (e₁ e₂ : LayerIdx k N) (x : TowerMod R m k N) :
    eps e₁ (eps e₂ x) + eps e₂ (eps e₁ x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, eps_apply]
  by_cases h1 : e₁ ∈ I <;> by_cases h2 : e₂ ∈ I
  · rcases lt_trichotomy e₁ e₂ with h12 | rfl | h21
    · have h2' : e₂ ∈ I.erase e₁ := Finset.mem_erase.mpr ⟨ne_of_gt h12, h2⟩
      have h1' : e₁ ∈ I.erase e₂ := Finset.mem_erase.mpr ⟨ne_of_lt h12, h1⟩
      rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left h2, ite_eq_left h1',
          extSign_erase_gt h12 h1, extSign_erase_lt h12 I, Finset.erase_right_comm]
      push_cast; ring
    · simp
    · have h2' : e₂ ∈ I.erase e₁ := Finset.mem_erase.mpr ⟨ne_of_lt h21, h2⟩
      have h1' : e₁ ∈ I.erase e₂ := Finset.mem_erase.mpr ⟨ne_of_gt h21, h1⟩
      rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left h2, ite_eq_left h1',
          extSign_erase_lt h21 I, extSign_erase_gt h21 h2, Finset.erase_right_comm]
      push_cast; ring
  · have h2' : e₂ ∉ I.erase e₁ := fun h => h2 (Finset.mem_of_mem_erase h)
    simp [h1, h2, h2']
  · have h1' : e₁ ∉ I.erase e₂ := fun h => h1 (Finset.mem_of_mem_erase h)
    simp [h1, h2, h1']
  · simp [h1, h2]

lemma iota_anticomm (e₁ e₂ : LayerIdx k N) (x : TowerMod R m k N) :
    iota e₁ (iota e₂ x) + iota e₂ (iota e₁ x) = 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, Pi.zero_apply, iota_apply]
  by_cases h1 : e₁ ∉ I <;> by_cases h2 : e₂ ∉ I
  · rcases lt_trichotomy e₁ e₂ with h12 | rfl | h21
    · have h2' : e₂ ∉ insert e₁ I := by simp [ne_of_gt h12, h2]
      have h1' : e₁ ∉ insert e₂ I := by simp [ne_of_lt h12, h1]
      rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left h2, ite_eq_left h1',
          extSign_insert_gt h12 h1, extSign_insert_lt h12 I, Finset.insert_comm]
      push_cast; ring
    · simp
    · have h2' : e₂ ∉ insert e₁ I := by simp [ne_of_lt h21, h2]
      have h1' : e₁ ∉ insert e₂ I := by simp [ne_of_gt h21, h1]
      rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left h2, ite_eq_left h1',
          extSign_insert_lt h21 I, extSign_insert_gt h21 h2, Finset.insert_comm]
      push_cast; ring
  · push Not at h2
    have h2' : e₂ ∈ insert e₁ I := Finset.mem_insert_of_mem h2
    simp [h1, h2, h2']
  · push Not at h1
    have h1' : e₁ ∈ insert e₂ I := Finset.mem_insert_of_mem h1
    simp [h1, h2, h1']
  · simp [h1, h2]

lemma eps_iota_anticomm (e₁ e₂ : LayerIdx k N) (x : TowerMod R m k N) :
    eps e₁ (iota e₂ x) + iota e₂ (eps e₁ x) = if e₁ = e₂ then x else 0 := by
  ext ⟨S, I⟩
  simp only [Pi.add_apply, eps_apply, iota_apply]
  rcases lt_trichotomy e₁ e₂ with h12 | rfl | h21
  · rw [ite_eq_right (ne_of_lt h12), Pi.zero_apply]
    by_cases h1 : e₁ ∈ I <;> by_cases h2 : e₂ ∉ I
    · have h2' : e₂ ∉ I.erase e₁ := fun h => h2 (Finset.mem_of_mem_erase h)
      have h1' : e₁ ∈ insert e₂ I := Finset.mem_insert_of_mem h1
      have hcomm : insert e₂ (I.erase e₁) = (insert e₂ I).erase e₁ := by
        rw [Finset.erase_insert_of_ne (ne_of_gt h12)]
      rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left h2, ite_eq_left h1', hcomm,
          extSign_erase_gt h12 h1, extSign_insert_lt h12 I]
      push_cast; ring
    · push Not at h2
      have h2' : e₂ ∈ I.erase e₁ := Finset.mem_erase.mpr ⟨ne_of_gt h12, h2⟩
      simp [h1, h2, h2']
    · have h1' : e₁ ∉ insert e₂ I := by simp [ne_of_lt h12, h1]
      simp [h1, h2, h1']
    · simp [h1, h2]
  · rw [ite_eq_left rfl]
    by_cases h1 : e₁ ∈ I
    · have hnot : e₁ ∉ I.erase e₁ := Finset.notMem_erase e₁ I
      rw [ite_eq_left h1, ite_eq_left hnot, ite_eq_right (not_not.mpr h1), add_zero,
          extSign_erase_self, Finset.insert_erase h1, ← mul_assoc]
      have hsq : ((extSign e₁ I : R) * (extSign e₁ I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
    · have hmem : e₁ ∈ insert e₁ I := Finset.mem_insert_self e₁ I
      rw [ite_eq_right h1, ite_eq_left h1, ite_eq_left hmem, zero_add,
          extSign_insert_self, Finset.erase_insert h1, ← mul_assoc]
      have hsq : ((extSign e₁ I : R) * (extSign e₁ I : R)) = 1 := by
        rw [← Int.cast_mul, extSign_sq, Int.cast_one]
      rw [hsq, one_mul]
  · rw [ite_eq_right (ne_of_gt h21), Pi.zero_apply]
    by_cases h1 : e₁ ∈ I <;> by_cases h2 : e₂ ∉ I
    · have h2' : e₂ ∉ I.erase e₁ := fun h => h2 (Finset.mem_of_mem_erase h)
      have h1' : e₁ ∈ insert e₂ I := Finset.mem_insert_of_mem h1
      have hcomm : insert e₂ (I.erase e₁) = (insert e₂ I).erase e₁ := by
        rw [Finset.erase_insert_of_ne (ne_of_lt h21)]
      rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left h2, ite_eq_left h1', hcomm,
          extSign_erase_lt h21 I, extSign_insert_gt h21 h2]
      push_cast; ring
    · push Not at h2
      have h2' : e₂ ∈ I.erase e₁ := Finset.mem_erase.mpr ⟨ne_of_lt h21, h2⟩
      simp [h1, h2, h2']
    · have h1' : e₁ ∉ insert e₂ I := by simp [ne_of_gt h21, h1]
      simp [h1, h2, h1']
    · simp [h1, h2]

/-- Commutator identity `[ι_{e₁} ι_{e₂}, ε_{e₃}] = δ_{e₂,e₃} ι_{e₁} - δ_{e₁,e₃} ι_{e₂}`. -/
lemma comm_iota_iota_eps (e₁ e₂ e₃ : LayerIdx k N) (x : TowerMod R m k N) :
    iota e₁ (iota e₂ (eps e₃ x)) - eps e₃ (iota e₁ (iota e₂ x)) =
      (if e₂ = e₃ then iota e₁ x else 0) - (if e₁ = e₃ then iota e₂ x else 0) := by
  have h1 : iota e₂ (eps e₃ x) = (if e₃ = e₂ then x else 0) - eps e₃ (iota e₂ x) :=
    eq_sub_of_add_eq' (eps_iota_anticomm e₃ e₂ x)
  have h2 : iota e₁ (eps e₃ (iota e₂ x)) =
      (if e₃ = e₁ then iota e₂ x else 0) - eps e₃ (iota e₁ (iota e₂ x)) :=
    eq_sub_of_add_eq' (eps_iota_anticomm e₃ e₁ (iota e₂ x))
  rw [h1, map_sub, h2]
  by_cases h23 : e₂ = e₃ <;> by_cases h13 : e₁ = e₃
  · simp [h23, h13]
  · have h13' : ¬ e₃ = e₁ := fun h => h13 h.symm
    simp [h23, h13, h13']
  · have h23' : ¬ e₃ = e₂ := fun h => h23 h.symm
    simp [h23, h23', h13]
  · have h23' : ¬ e₃ = e₂ := fun h => h23 h.symm
    have h13' : ¬ e₃ = e₁ := fun h => h13 h.symm
    simp [h23, h23', h13, h13']

/-! ### Base change along a ring homomorphism `φ : R →+* S` -/

/-- Entrywise base change `TowerMod R m k N → TowerMod S m k N` along `φ : R →+* S`. -/
def mapTower {S : Type*} [CommRing S] (φ : R →+* S) (x : TowerMod R m k N) :
    TowerMod S m k N :=
  fun q => φ (x q)

@[simp] lemma mapTower_apply {S : Type*} [CommRing S] (φ : R →+* S)
    (x : TowerMod R m k N) (q : Finset (Fin m) × Finset (LayerIdx k N)) :
    mapTower φ x q = φ (x q) := rfl

lemma mapTower_zero {S : Type*} [CommRing S] (φ : R →+* S) :
    mapTower φ (0 : TowerMod R m k N) = 0 := by ext q; simp

lemma mapTower_add {S : Type*} [CommRing S] (φ : R →+* S) (x y : TowerMod R m k N) :
    mapTower φ (x + y) = mapTower φ x + mapTower φ y := by ext q; simp

lemma mapTower_sub {S : Type*} [CommRing S] (φ : R →+* S) (x y : TowerMod R m k N) :
    mapTower φ (x - y) = mapTower φ x - mapTower φ y := by ext q; simp

lemma mapTower_smul {S : Type*} [CommRing S] (φ : R →+* S) (r : R) (x : TowerMod R m k N) :
    mapTower φ (r • x) = φ r • mapTower φ x := by ext q; simp

lemma mapTower_mulA {S : Type*} [CommRing S] (φ : R →+* S)
    (a : SqZeroAlg R m) (x : TowerMod R m k N) :
    mapTower φ (mulA a x) = mulA (SqZeroAlg.map φ a) (mapTower φ x) := by
  ext ⟨S', I⟩; simp [map_sum, map_mul]

lemma mapTower_eps {S : Type*} [CommRing S] (φ : R →+* S) (e : LayerIdx k N)
    (x : TowerMod R m k N) :
    mapTower φ (eps e x) = eps e (mapTower φ x) := by
  ext ⟨S', I⟩; simp only [mapTower_apply, eps_apply]; split_ifs <;> simp

lemma mapTower_iota {S : Type*} [CommRing S] (φ : R →+* S) (e : LayerIdx k N)
    (x : TowerMod R m k N) :
    mapTower φ (iota e x) = iota e (mapTower φ x) := by
  ext ⟨S', I⟩; simp only [mapTower_apply, iota_apply]; split_ifs <;> simp

end Basic

end TowerMod

/-! ### Weight gradings `towerWeight` and `jTowerWeight` -/

section Weights

/-- Layer-`(k + 1)` weight `h_{k+1} = 2|S| + ∑_{e ∈ I} (p^{k+1} - 2 p^{e.1})`. -/
def towerWeight (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) : ℤ :=
  2 * (S.card : ℤ) + ∑ e ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))

/-- Combined weight `J_{k+1} = 2|S| + ∑_{e ∈ I} (2 p^k - 2 p^{e.1})`. -/
def jTowerWeight (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) : ℤ :=
  2 * (S.card : ℤ) + ∑ e ∈ I, (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))

lemma towerWeight_eq_jTowerWeight_add (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    towerWeight p k S I =
      jTowerWeight p k S I + ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) * (I.card : ℤ) := by
  unfold towerWeight jTowerWeight
  have hsum :
      ∑ e ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) =
        (∑ e ∈ I, (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))) +
          ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) * (I.card : ℤ) := by
    have hconst :
        ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) * (I.card : ℤ) =
          ∑ _e ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ k : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hsum]
  ring

lemma towerWeight_term_nonneg {p k : ℕ} (hp : 2 ≤ p) {N : Fin (k + 1) → ℕ}
    (e : LayerIdx (k + 1) N) :
    (0 : ℤ) ≤ (p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ) := by
  have he : (e.1 : ℕ) ≤ k := Nat.le_of_lt_succ e.1.isLt
  have hpow1 : p ^ (e.1 : ℕ) ≤ p ^ k := Nat.pow_le_pow_right (by omega) he
  have hpow2 : 2 * p ^ (e.1 : ℕ) ≤ p ^ (k + 1) := by
    calc 2 * p ^ (e.1 : ℕ) ≤ 2 * p ^ k := Nat.mul_le_mul_left 2 hpow1
      _ ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hp
      _ = p ^ (k + 1) := (pow_succ' p k).symm
  have hpow2Z : 2 * (p ^ (e.1 : ℕ) : ℤ) ≤ (p ^ (k + 1) : ℤ) := by exact_mod_cast hpow2
  omega

/-- `0 ≤ towerWeight p k S I` holds uniformly for all `p ≥ 2` (including `p = 2`). -/
lemma towerWeight_nonneg {p k : ℕ} (hp : 2 ≤ p) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    0 ≤ towerWeight p k S I := by
  unfold towerWeight
  have h1 : (0 : ℤ) ≤ 2 * (S.card : ℤ) := by positivity
  have h2 : (0 : ℤ) ≤ ∑ e ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) :=
    Finset.sum_nonneg fun e _ => towerWeight_term_nonneg hp e
  linarith

lemma jTowerWeight_term_nonneg {p k : ℕ} (hp : 1 ≤ p) {N : Fin (k + 1) → ℕ}
    (e : LayerIdx (k + 1) N) :
    (0 : ℤ) ≤ 2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ) := by
  have he : (e.1 : ℕ) ≤ k := Nat.le_of_lt_succ e.1.isLt
  have hpow : p ^ (e.1 : ℕ) ≤ p ^ k := Nat.pow_le_pow_right hp he
  have hpowZ : (p ^ (e.1 : ℕ) : ℤ) ≤ (p ^ k : ℤ) := by exact_mod_cast hpow
  omega

lemma jTowerWeight_nonneg {p k : ℕ} (hp : 1 ≤ p) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    0 ≤ jTowerWeight p k S I := by
  unfold jTowerWeight
  have h1 : (0 : ℤ) ≤ 2 * (S.card : ℤ) := by positivity
  have h2 : (0 : ℤ) ≤ ∑ e ∈ I, (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) :=
    Finset.sum_nonneg fun e _ => jTowerWeight_term_nonneg hp e
  linarith

lemma towerWeight_le_bound (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    towerWeight p k S I ≤
      2 * (m : ℤ) + (p ^ (k + 1) : ℤ) * (Fintype.card (LayerIdx (k + 1) N) : ℤ) := by
  unfold towerWeight
  have hS : (S.card : ℤ) ≤ (m : ℤ) := by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hI : (I.card : ℤ) ≤ (Fintype.card (LayerIdx (k + 1) N) : ℤ) := by
    exact_mod_cast Finset.card_le_univ I
  have hsum : ∑ e ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) ≤
      (p ^ (k + 1) : ℤ) * (I.card : ℤ) := by
    have hconst : (p ^ (k + 1) : ℤ) * (I.card : ℤ) = ∑ _e ∈ I, (p ^ (k + 1) : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun e _ => ?_
    have hnonneg : (0 : ℤ) ≤ 2 * (p ^ (e.1 : ℕ) : ℤ) := by positivity
    linarith
  have hmul : (p ^ (k + 1) : ℤ) * (I.card : ℤ) ≤
      (p ^ (k + 1) : ℤ) * (Fintype.card (LayerIdx (k + 1) N) : ℤ) :=
    mul_le_mul_of_nonneg_left hI (by positivity)
  linarith

/-- An element of `TowerMod R m (k + 1) N` is homogeneous of `towerWeight` `h`. -/
def IsTWeight {R : Type*} [CommRing R] (p k : ℕ) (h : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (x : TowerMod R m (k + 1) N) : Prop :=
  ∀ S I, towerWeight p k S I ≠ h → x (S, I) = 0

/-- Projection onto `towerWeight` `h`. -/
def tWeightProj {R : Type*} [CommRing R] (p k : ℕ) (h : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ} :
    TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N where
  toFun x q := if towerWeight p k q.1 q.2 = h then x q else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] lemma tWeightProj_apply {R : Type*} [CommRing R] (p k : ℕ) (h : ℤ)
    {m : ℕ} {N : Fin (k + 1) → ℕ} (x : TowerMod R m (k + 1) N)
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    tWeightProj p k h x (S, I) = if towerWeight p k S I = h then x (S, I) else 0 := rfl

lemma isTWeight_tWeightProj {R : Type*} [CommRing R] (p k : ℕ) (h : ℤ)
    {m : ℕ} {N : Fin (k + 1) → ℕ} (x : TowerMod R m (k + 1) N) :
    IsTWeight p k h (tWeightProj p k h x) := fun S I hne => by simp [hne]

lemma IsTWeight.tWeightProj_eq {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {x : TowerMod R m (k + 1) N} (hx : IsTWeight p k h x) :
    tWeightProj p k h x = x := by
  ext ⟨S, I⟩
  by_cases h' : towerWeight p k S I = h
  · simp [h']
  · simp [h', hx S I h']

lemma IsTWeight.zero {R : Type*} [CommRing R] (p k : ℕ) (h : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ} :
    IsTWeight p k h (0 : TowerMod R m (k + 1) N) := fun _ _ _ => rfl

lemma IsTWeight.add {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {x y : TowerMod R m (k + 1) N}
    (hx : IsTWeight p k h x) (hy : IsTWeight p k h y) :
    IsTWeight p k h (x + y) := fun S I hne => by simp [hx S I hne, hy S I hne]

lemma IsTWeight.neg {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {x : TowerMod R m (k + 1) N}
    (hx : IsTWeight p k h x) :
    IsTWeight p k h (-x) := fun S I hne => by simp [hx S I hne]

lemma IsTWeight.sub {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {x y : TowerMod R m (k + 1) N}
    (hx : IsTWeight p k h x) (hy : IsTWeight p k h y) :
    IsTWeight p k h (x - y) := fun S I hne => by simp [hx S I hne, hy S I hne]

lemma IsTWeight.smul {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (r : R) {x : TowerMod R m (k + 1) N}
    (hx : IsTWeight p k h x) :
    IsTWeight p k h (r • x) := fun S I hne => by simp [hx S I hne]

lemma IsTWeight.sum {R : Type*} [CommRing R] {ι : Type*} {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (s : Finset ι) (f : ι → TowerMod R m (k + 1) N)
    (hf : ∀ i ∈ s, IsTWeight p k h (f i)) :
    IsTWeight p k h (∑ i ∈ s, f i) := by
  intro S I hne
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S I hne

lemma mapTower_isTWeight {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p k : ℕ} {h : ℤ} {m : ℕ} {N : Fin (k + 1) → ℕ}
    {x : TowerMod R m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k h (TowerMod.mapTower φ x) := fun S' I hne => by
  simp [hx S' I hne]

lemma eq_zero_of_isTWeight_neg {R : Type*} [CommRing R] {p k : ℕ} (hp : 2 ≤ p)
    {m : ℕ} {N : Fin (k + 1) → ℕ} {h : ℤ} (hneg : h < 0)
    {x : TowerMod R m (k + 1) N} (hx : IsTWeight p k h x) :
    x = 0 := by
  ext ⟨S, I⟩
  exact hx S I (ne_of_gt (lt_of_lt_of_le hneg (towerWeight_nonneg hp S I)))

lemma IsTWeight.mulA {R : Type*} [CommRing R] {p k e : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {a : SqZeroAlg R m} {x : TowerMod R m (k + 1) N}
    (ha : a.IsHomog e) (hx : IsTWeight p k h x) :
    IsTWeight p k (h + 2 * (e : ℤ)) (TowerMod.mulA a x) := by
  intro S I hne
  rw [TowerMod.mulA_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  by_cases hJe : J.card = e
  · have hsub := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hne' : towerWeight p k (S \ J) I ≠ h := by
      unfold towerWeight at hne ⊢
      omega
    rw [hx (S \ J) I hne', mul_zero]
  · rw [ha J hJe, zero_mul]

lemma IsTWeight.eps {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (e : LayerIdx (k + 1) N)
    {x : TowerMod R m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k (h + ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))) (TowerMod.eps e x) := by
  intro S I hne
  rw [TowerMod.eps_apply]
  split_ifs with he
  · have hsum :
        (∑ e' ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) =
          (∑ e' ∈ I.erase e, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) +
            ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) := by
      rw [← Finset.add_sum_erase I _ he]
      ring
    have hne' : towerWeight p k S (I.erase e) ≠ h := by
      unfold towerWeight at hne ⊢
      rw [hsum] at hne
      intro heq
      apply hne
      linarith
    rw [hx S (I.erase e) hne', mul_zero]
  · rfl

lemma IsTWeight.iota {R : Type*} [CommRing R] {p k : ℕ} {h : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (e : LayerIdx (k + 1) N)
    {x : TowerMod R m (k + 1) N} (hx : IsTWeight p k h x) :
    IsTWeight p k (h - ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))) (TowerMod.iota e x) := by
  intro S I hne
  rw [TowerMod.iota_apply]
  by_cases he : e ∉ I
  · rw [ite_eq_left he]
    have hsum :
        (∑ e' ∈ insert e I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) =
          (∑ e' ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) +
            ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) := by
      rw [Finset.sum_insert he]
      ring
    have hne' : towerWeight p k S (insert e I) ≠ h := by
      unfold towerWeight at hne ⊢
      intro heq
      apply hne
      rw [hsum] at heq
      linarith
    rw [hx S (insert e I) hne', mul_zero]
  · rw [ite_eq_right he]

/-- An element of `TowerMod R m (k + 1) N` is homogeneous of `jTowerWeight` `J`. -/
def IsJWeight {R : Type*} [CommRing R] (p k : ℕ) (J : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (x : TowerMod R m (k + 1) N) : Prop :=
  ∀ S I, jTowerWeight p k S I ≠ J → x (S, I) = 0

/-- Projection onto `jTowerWeight` `J`. -/
def jWeightProj {R : Type*} [CommRing R] (p k : ℕ) (J : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ} :
    TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N where
  toFun x q := if jTowerWeight p k q.1 q.2 = J then x q else 0
  map_add' x y := by ext ⟨S, I⟩; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext ⟨S, I⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] lemma jWeightProj_apply {R : Type*} [CommRing R] (p k : ℕ) (J : ℤ)
    {m : ℕ} {N : Fin (k + 1) → ℕ} (x : TowerMod R m (k + 1) N)
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    jWeightProj p k J x (S, I) = if jTowerWeight p k S I = J then x (S, I) else 0 := rfl

lemma isJWeight_jWeightProj {R : Type*} [CommRing R] (p k : ℕ) (J : ℤ)
    {m : ℕ} {N : Fin (k + 1) → ℕ} (x : TowerMod R m (k + 1) N) :
    IsJWeight p k J (jWeightProj p k J x) := fun S I hne => by simp [hne]

lemma IsJWeight.zero {R : Type*} [CommRing R] (p k : ℕ) (J : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ} :
    IsJWeight p k J (0 : TowerMod R m (k + 1) N) := fun _ _ _ => rfl

lemma IsJWeight.add {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {x y : TowerMod R m (k + 1) N}
    (hx : IsJWeight p k J x) (hy : IsJWeight p k J y) :
    IsJWeight p k J (x + y) := fun S I hne => by simp [hx S I hne, hy S I hne]

lemma IsJWeight.sub {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {x y : TowerMod R m (k + 1) N}
    (hx : IsJWeight p k J x) (hy : IsJWeight p k J y) :
    IsJWeight p k J (x - y) := fun S I hne => by simp [hx S I hne, hy S I hne]

lemma IsJWeight.smul {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (r : R) {x : TowerMod R m (k + 1) N}
    (hx : IsJWeight p k J x) :
    IsJWeight p k J (r • x) := fun S I hne => by simp [hx S I hne]

lemma IsJWeight.sum {R : Type*} [CommRing R] {ι : Type*} {p k : ℕ} {J : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (s : Finset ι) (f : ι → TowerMod R m (k + 1) N)
    (hf : ∀ i ∈ s, IsJWeight p k J (f i)) :
    IsJWeight p k J (∑ i ∈ s, f i) := by
  intro S I hne
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi S I hne

lemma IsJWeight.mulA {R : Type*} [CommRing R] {p k e : ℕ} {J : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} {a : SqZeroAlg R m} {x : TowerMod R m (k + 1) N}
    (ha : a.IsHomog e) (hx : IsJWeight p k J x) :
    IsJWeight p k (J + 2 * (e : ℤ)) (TowerMod.mulA a x) := by
  intro S I hne
  rw [TowerMod.mulA_apply]
  refine Finset.sum_eq_zero fun L hL => ?_
  by_cases hLe : L.card = e
  · have hsub := Finset.mem_powerset.mp hL
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hne' : jTowerWeight p k (S \ L) I ≠ J := by
      unfold jTowerWeight at hne ⊢
      omega
    rw [hx (S \ L) I hne', mul_zero]
  · rw [ha L hLe, zero_mul]

lemma IsJWeight.eps {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (e : LayerIdx (k + 1) N)
    {x : TowerMod R m (k + 1) N} (hx : IsJWeight p k J x) :
    IsJWeight p k (J + (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))) (TowerMod.eps e x) := by
  intro S I hne
  rw [TowerMod.eps_apply]
  split_ifs with he
  · have hsum :
        (∑ e' ∈ I, (2 * (p ^ k : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) =
          (∑ e' ∈ I.erase e, (2 * (p ^ k : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) +
            (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) := by
      rw [← Finset.add_sum_erase I _ he]
      ring
    have hne' : jTowerWeight p k S (I.erase e) ≠ J := by
      unfold jTowerWeight at hne ⊢
      rw [hsum] at hne
      intro heq
      apply hne
      linarith
    rw [hx S (I.erase e) hne', mul_zero]
  · rfl

end Weights

/-! ### Generalized tower differential `genTowerDiff` and `towerDiff` -/

section TowerDiff

/-- Generalized `(k + 1)`-layer tower differential:
    `∑ e, a e • ε_e + ∑ i, b i • ι_{(last k, i)}`. -/
def genTowerDiff {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : LayerIdx (k + 1) N → SqZeroAlg R m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg R m) :
    TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N :=
  (∑ e : LayerIdx (k + 1) N, TowerMod.mulALin (a e) ∘ₗ TowerMod.eps e) +
    ∑ i : Fin (N (Fin.last k)),
      TowerMod.mulALin (b i) ∘ₗ TowerMod.iota ⟨Fin.last k, i⟩

lemma genTowerDiff_apply {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : LayerIdx (k + 1) N → SqZeroAlg R m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg R m)
    (x : TowerMod R m (k + 1) N) :
    genTowerDiff a b x =
      (∑ e : LayerIdx (k + 1) N, TowerMod.mulA (a e) (TowerMod.eps e x)) +
        ∑ i : Fin (N (Fin.last k)),
          TowerMod.mulA (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x) := by
  simp [genTowerDiff, LinearMap.sum_apply]

lemma genTowerDiff_sq {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : LayerIdx (k + 1) N → SqZeroAlg R m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg R m)
    (hab : ∀ i : Fin (N (Fin.last k)), a ⟨Fin.last k, i⟩ * b i = 0)
    (x : TowerMod R m (k + 1) N) :
    genTowerDiff a b (genTowerDiff a b x) = 0 := by
  let Dε : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N :=
    ∑ e : LayerIdx (k + 1) N, TowerMod.mulALin (a e) ∘ₗ TowerMod.eps e
  let Dι : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N :=
    ∑ i : Fin (N (Fin.last k)), TowerMod.mulALin (b i) ∘ₗ TowerMod.iota ⟨Fin.last k, i⟩
  have hD : genTowerDiff a b = Dε + Dι := rfl
  have hε2 : ∀ y : TowerMod R m (k + 1) N, Dε (Dε y) = 0 := by
    intro y
    have hsum : Dε (Dε y) =
        ∑ q : LayerIdx (k + 1) N × LayerIdx (k + 1) N,
          TowerMod.mulA (a q.1 * a q.2) (TowerMod.eps q.1 (TowerMod.eps q.2 y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dε, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      simp only [TowerMod.mulALin_apply, TowerMod.eps_mulA, ← TowerMod.mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter fun q : LayerIdx (k + 1) N × LayerIdx (k + 1) N => q.1 < q.2
    let gtSet := Finset.univ.filter fun q : LayerIdx (k + 1) N × LayerIdx (k + 1) N => q.2 < q.1
    let eqSet := Finset.univ.filter fun q : LayerIdx (k + 1) N × LayerIdx (k + 1) N => q.1 = q.2
    have hunion : (Finset.univ : Finset (LayerIdx (k + 1) N × LayerIdx (k + 1) N)) =
        (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨e₁, e₂⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy e₁ e₂ with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet,
        TowerMod.mulA (a q.1 * a q.2) (TowerMod.eps q.1 (TowerMod.eps q.2 y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨e₁, e₂⟩ hq => ?_
      have h12 : e₁ = e₂ := (Finset.mem_filter.mp hq).2
      subst h12
      rw [TowerMod.eps_self, TowerMod.mulA_zero_right]
    have hgt : ∑ q ∈ gtSet,
        TowerMod.mulA (a q.1 * a q.2) (TowerMod.eps q.1 (TowerMod.eps q.2 y)) =
        ∑ q ∈ ltSet,
          TowerMod.mulA (a q.1 * a q.2) (TowerMod.eps q.2 (TowerMod.eps q.1 y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨e₁, e₂⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨e₁, e₂⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨e₁, e₂⟩ _; rfl
      · intro ⟨e₁, e₂⟩ _; rfl
      · intro ⟨e₁, e₂⟩ _; rw [mul_comm (a e₁) (a e₂)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨e₁, e₂⟩ _ => ?_
    rw [← TowerMod.mulA_add_right, TowerMod.eps_anticomm, TowerMod.mulA_zero_right]
  have hι2 : ∀ y : TowerMod R m (k + 1) N, Dι (Dι y) = 0 := by
    intro y
    have hsum : Dι (Dι y) =
        ∑ q : Fin (N (Fin.last k)) × Fin (N (Fin.last k)),
          TowerMod.mulA (b q.1 * b q.2)
            (TowerMod.iota ⟨Fin.last k, q.1⟩ (TowerMod.iota ⟨Fin.last k, q.2⟩ y)) := by
      rw [Fintype.sum_prod_type]
      simp only [Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [TowerMod.mulALin_apply, TowerMod.iota_mulA, ← TowerMod.mulA_mul]
    rw [hsum]
    let ltSet := Finset.univ.filter
      fun q : Fin (N (Fin.last k)) × Fin (N (Fin.last k)) => q.1 < q.2
    let gtSet := Finset.univ.filter
      fun q : Fin (N (Fin.last k)) × Fin (N (Fin.last k)) => q.2 < q.1
    let eqSet := Finset.univ.filter
      fun q : Fin (N (Fin.last k)) × Fin (N (Fin.last k)) => q.1 = q.2
    have hunion : (Finset.univ : Finset (Fin (N (Fin.last k)) × Fin (N (Fin.last k)))) =
        (ltSet ∪ gtSet) ∪ eqSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        ltSet, gtSet, eqSet]
      exact ⟨fun _ => by
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h), fun _ => trivial⟩
    have hd1 : Disjoint ltSet gtSet :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq0 : ∑ q ∈ eqSet,
        TowerMod.mulA (b q.1 * b q.2)
          (TowerMod.iota ⟨Fin.last k, q.1⟩ (TowerMod.iota ⟨Fin.last k, q.2⟩ y)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hq => ?_
      have hij : i = j := (Finset.mem_filter.mp hq).2
      subst hij
      rw [TowerMod.iota_self, TowerMod.mulA_zero_right]
    have hgt : ∑ q ∈ gtSet,
        TowerMod.mulA (b q.1 * b q.2)
          (TowerMod.iota ⟨Fin.last k, q.1⟩ (TowerMod.iota ⟨Fin.last k, q.2⟩ y)) =
        ∑ q ∈ ltSet,
          TowerMod.mulA (b q.1 * b q.2)
            (TowerMod.iota ⟨Fin.last k, q.2⟩ (TowerMod.iota ⟨Fin.last k, q.1⟩ y)) := by
      refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ hq; simp [ltSet, gtSet] at hq ⊢; exact hq
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rfl
      · intro ⟨i, j⟩ _; rw [mul_comm (b i) (b j)]
    rw [heq0, add_zero, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [← TowerMod.mulA_add_right, TowerMod.iota_anticomm, TowerMod.mulA_zero_right]
  have hcross : Dε (Dι x) + Dι (Dε x) = 0 := by
    have h1 : Dε (Dι x) = ∑ e : LayerIdx (k + 1) N, ∑ i : Fin (N (Fin.last k)),
        TowerMod.mulA (a e * b i) (TowerMod.eps e (TowerMod.iota ⟨Fin.last k, i⟩ x)) := by
      simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [TowerMod.mulALin_apply, TowerMod.eps_mulA, ← TowerMod.mulA_mul]
    have h2 : Dι (Dε x) = ∑ e : LayerIdx (k + 1) N, ∑ i : Fin (N (Fin.last k)),
        TowerMod.mulA (a e * b i) (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.eps e x)) := by
      have h2' : Dι (Dε x) = ∑ i : Fin (N (Fin.last k)), ∑ e : LayerIdx (k + 1) N,
          TowerMod.mulA (b i * a e) (TowerMod.iota ⟨Fin.last k, i⟩ (TowerMod.eps e x)) := by
        simp only [Dε, Dι, LinearMap.sum_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [TowerMod.mulALin_apply, TowerMod.iota_mulA, ← TowerMod.mulA_mul]
      rw [h2', Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (b i) (a e)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← TowerMod.mulA_add_right, TowerMod.eps_iota_anticomm]
    split_ifs with hei
    · subst hei
      rw [hab i, TowerMod.mulA_zero_left]
    · rw [TowerMod.mulA_zero_right]
  rw [hD]
  simp only [LinearMap.add_apply, map_add, hε2, hι2, zero_add, add_zero]
  rw [add_comm (Dι (Dε x)) (Dε (Dι x))]
  exact hcross

lemma mapTower_genTowerDiff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (a : LayerIdx (k + 1) N → SqZeroAlg R m)
    (b : Fin (N (Fin.last k)) → SqZeroAlg R m)
    (x : TowerMod R m (k + 1) N) :
    TowerMod.mapTower φ (genTowerDiff a b x) =
      genTowerDiff (fun e => SqZeroAlg.map φ (a e)) (fun i => SqZeroAlg.map φ (b i))
        (TowerMod.mapTower φ x) := by
  rw [genTowerDiff_apply, genTowerDiff_apply]
  ext ⟨S', I⟩
  simp only [TowerMod.mapTower_apply, Finset.sum_apply, Pi.add_apply, map_sum, map_add]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    have h1 := congrFun (TowerMod.mapTower_mulA φ (a e) (TowerMod.eps e x)) (S', I)
    simp only [TowerMod.mapTower_apply, TowerMod.mapTower_eps] at h1
    exact h1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := congrFun
      (TowerMod.mapTower_mulA φ (b i) (TowerMod.iota ⟨Fin.last k, i⟩ x)) (S', I)
    simp only [TowerMod.mapTower_apply, TowerMod.mapTower_iota] at h2
    exact h2

/-- The `(k + 1)`-layer weighted Koszul differential `D^{(k+1)}` on `TowerMod R m (k + 1) N`. -/
def towerDiff {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R) :
    TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N :=
  genTowerDiff
    (fun e => divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
    (fun i => τ i •
      (divPow (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1))

lemma towerDiff_apply {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R)
    (x : TowerMod R m (k + 1) N) :
    towerDiff p k hN u τ x =
      (∑ e : LayerIdx (k + 1) N,
        TowerMod.mulA
          (divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
          (TowerMod.eps e x)) +
      ∑ i : Fin (N (Fin.last k)),
        τ i • TowerMod.mulA
          ((divPow (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1))
          (TowerMod.iota ⟨Fin.last k, i⟩ x) := by
  simp only [towerDiff, genTowerDiff_apply, TowerMod.mulA_smul_left]

lemma towerDiff_sq {R : Type*} [CommRing R] {p k m : ℕ} [CharP R p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    (τ : Fin (N (Fin.last k)) → R) (x : TowerMod R m (k + 1) N) :
    towerDiff p k hN u τ (towerDiff p k hN u τ x) = 0 := by
  refine genTowerDiff_sq _ _ (fun i => ?_) x
  simp only [Fin.val_last]
  let v := u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩
  rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le,
      divPow_pow_char_eq_zero hp v (Nat.one_le_pow k p hp.pos), smul_zero]

lemma towerDiff_isWeight {R : Type*} [CommRing R] {p k : ℕ} (hp : 1 ≤ p)
    {m : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    (τ : Fin (N (Fin.last k)) → R) {h : ℤ} {x : TowerMod R m (k + 1) N}
    (hx : IsTWeight p k h x) :
    IsTWeight p k (h + (p ^ (k + 1) : ℤ)) (towerDiff p k hN u τ x) := by
  rw [towerDiff_apply]
  refine IsTWeight.add (IsTWeight.sum Finset.univ _ fun e _ => ?_)
    (IsTWeight.sum Finset.univ _ fun i _ => ?_)
  · let v := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    have h1 := (hx.eps e).mulA (divPow_isHomog v (p ^ (e.1 : ℕ)))
    have heq :
        h + ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) + 2 * ((p ^ (e.1 : ℕ) : ℕ) : ℤ) =
          h + (p ^ (k + 1) : ℤ) := by
      push_cast; ring
    rwa [heq] at h1
  · let v := u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩
    have h2 := ((hx.iota ⟨Fin.last k, i⟩).mulA
      ((divPow_isHomog v (p ^ k)).pow (p - 1))).smul (τ i)
    have hlast : ((⟨Fin.last k, i⟩ : LayerIdx (k + 1) N).1 : ℕ) = k := Fin.val_last k
    have heq :
        h - ((p ^ (k + 1) : ℤ) - 2 * (p ^ ((⟨Fin.last k, i⟩ : LayerIdx (k + 1) N).1 : ℕ) : ℤ)) +
            2 * (((p - 1) * p ^ k : ℕ) : ℤ) =
          h + (p ^ (k + 1) : ℤ) := by
      rw [hlast]
      push_cast [hp]
      rw [pow_succ']
      ring
    rwa [heq] at h2

lemma towerDiff_zero_isJWeight {R : Type*} [CommRing R] {p k : ℕ}
    {m : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    {J : ℤ} {x : TowerMod R m (k + 1) N} (hx : IsJWeight p k J x) :
    IsJWeight p k (J + 2 * (p ^ k : ℤ)) (towerDiff p k hN u 0 x) := by
  rw [towerDiff_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  refine IsJWeight.sum Finset.univ _ fun e _ => ?_
  let v := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
  have h1 := (hx.eps e).mulA (divPow_isHomog v (p ^ (e.1 : ℕ)))
  have heq :
      J + (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) + 2 * ((p ^ (e.1 : ℕ) : ℕ) : ℤ) =
        J + 2 * (p ^ k : ℤ) := by
    push_cast; ring
  rwa [heq] at h1

lemma mapTower_towerDiff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p k m : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R)
    (x : TowerMod R m (k + 1) N) :
    TowerMod.mapTower φ (towerDiff p k hN u τ x) =
      towerDiff p k hN (fun i a => φ (u i a)) (fun i => φ (τ i)) (TowerMod.mapTower φ x) := by
  unfold towerDiff
  rw [mapTower_genTowerDiff]
  have ha : (fun e : LayerIdx (k + 1) N =>
      SqZeroAlg.map φ
        (divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))) =
      fun e : LayerIdx (k + 1) N =>
        divPow ((fun i a => φ (u i a)) ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
          (p ^ (e.1 : ℕ)) :=
    funext fun e => map_divPow φ _ _
  have hb : (fun i : Fin (N (Fin.last k)) =>
      SqZeroAlg.map φ
        (τ i • (divPow (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩)
          (p ^ k)) ^ (p - 1))) =
      fun i : Fin (N (Fin.last k)) =>
        (fun j => φ (τ j)) i •
          (divPow ((fun j a => φ (u j a))
            ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1) := by
    funext i
    have hsmul : ∀ (c : R) (y : SqZeroAlg R m),
        SqZeroAlg.map φ (c • y) = φ c • SqZeroAlg.map φ y := fun c y => by
      ext S'; simp [map_mul]
    rw [hsmul, map_pow, map_divPow]
  rw [ha, hb]

end TowerDiff

/-! ### Section 2: Cohomology predicates, `tCohomAnn`, and field-extension transfer -/

section TCohomologyDefs

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A weight-`h` cycle for a differential `D` on `TowerMod R m (k + 1) N`. -/
def IsTCycle (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (h : ℤ) (x : TowerMod R m (k + 1) N) : Prop :=
  IsTWeight p k h x ∧ D x = 0

/-- A weight-`h` boundary for a differential `D` of weight shift `+p^{k+1}` on `TowerMod R m (k + 1) N`. -/
def IsTBoundary (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (h : ℤ) (x : TowerMod R m (k + 1) N) : Prop :=
  ∃ y : TowerMod R m (k + 1) N, IsTWeight p k (h - (p ^ (k + 1) : ℤ)) y ∧ D y = x

/-- Cohomology of `D` vanishes in weight `h`: every weight-`h` cycle is a boundary. -/
def TCohomVanishes (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (h : ℤ) : Prop :=
  ∀ x : TowerMod R m (k + 1) N, IsTCycle p k D h x → IsTBoundary p k D h x

/-- Cohomology of `D` is nonzero in weight `h`. -/
def THasNonzeroCohom (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (h : ℤ) : Prop :=
  ∃ x : TowerMod R m (k + 1) N, IsTCycle p k D h x ∧ ¬ IsTBoundary p k D h x

lemma not_tCohomVanishes_iff (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N) (h : ℤ) :
    ¬ TCohomVanishes p k D h ↔ THasNonzeroCohom p k D h := by
  unfold TCohomVanishes THasNonzeroCohom
  push Not
  rfl

section CycleBoundaryLemmas

variable {k : ℕ} {N : Fin (k + 1) → ℕ} {p : ℕ}
  {D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N} {h : ℤ}

lemma IsTCycle.zero : IsTCycle p k D h (0 : TowerMod R m (k + 1) N) :=
  ⟨IsTWeight.zero p k h, map_zero D⟩

lemma IsTCycle.add {x y : TowerMod R m (k + 1) N}
    (hx : IsTCycle p k D h x) (hy : IsTCycle p k D h y) :
    IsTCycle p k D h (x + y) :=
  ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩

lemma IsTCycle.neg {x : TowerMod R m (k + 1) N} (hx : IsTCycle p k D h x) :
    IsTCycle p k D h (-x) :=
  ⟨hx.1.neg, by rw [map_neg, hx.2, neg_zero]⟩

lemma IsTCycle.sub {x y : TowerMod R m (k + 1) N}
    (hx : IsTCycle p k D h x) (hy : IsTCycle p k D h y) :
    IsTCycle p k D h (x - y) :=
  ⟨hx.1.sub hy.1, by rw [map_sub, hx.2, hy.2, sub_zero]⟩

lemma IsTCycle.smul (r : R) {x : TowerMod R m (k + 1) N} (hx : IsTCycle p k D h x) :
    IsTCycle p k D h (r • x) :=
  ⟨hx.1.smul r, by rw [map_smul, hx.2, smul_zero]⟩

lemma IsTCycle.sum {ι : Type*} (s : Finset ι) (f : ι → TowerMod R m (k + 1) N)
    (hf : ∀ i ∈ s, IsTCycle p k D h (f i)) :
    IsTCycle p k D h (∑ i ∈ s, f i) :=
  ⟨IsTWeight.sum s f (fun i hi => (hf i hi).1),
   by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (hf i hi).2⟩

lemma IsTBoundary.zero : IsTBoundary p k D h (0 : TowerMod R m (k + 1) N) :=
  ⟨0, IsTWeight.zero p k (h - (p ^ (k + 1) : ℤ)), map_zero D⟩

lemma IsTBoundary.add {x y : TowerMod R m (k + 1) N}
    (hx : IsTBoundary p k D h x) (hy : IsTBoundary p k D h y) :
    IsTBoundary p k D h (x + y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux + uy, hux.add huy, map_add D ux uy⟩

lemma IsTBoundary.neg {x : TowerMod R m (k + 1) N} (hx : IsTBoundary p k D h x) :
    IsTBoundary p k D h (-x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨-u, hu.neg, map_neg D u⟩

lemma IsTBoundary.sub {x y : TowerMod R m (k + 1) N}
    (hx : IsTBoundary p k D h x) (hy : IsTBoundary p k D h y) :
    IsTBoundary p k D h (x - y) := by
  rcases hx with ⟨ux, hux, rfl⟩
  rcases hy with ⟨uy, huy, rfl⟩
  exact ⟨ux - uy, hux.sub huy, map_sub D ux uy⟩

lemma IsTBoundary.smul (r : R) {x : TowerMod R m (k + 1) N} (hx : IsTBoundary p k D h x) :
    IsTBoundary p k D h (r • x) := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨r • u, hu.smul r, map_smul D r u⟩

lemma IsTBoundary.sum {ι : Type*} (s : Finset ι) (f : ι → TowerMod R m (k + 1) N)
    (hf : ∀ i ∈ s, IsTBoundary p k D h (f i)) :
    IsTBoundary p k D h (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (IsTBoundary.zero (p := p) (k := k) (D := D) (h := h))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsTBoundary.isTWeight
    (hD_wt : ∀ h' x, IsTWeight p k h' x → IsTWeight p k (h' + (p ^ (k + 1) : ℤ)) (D x))
    {x : TowerMod R m (k + 1) N} (hx : IsTBoundary p k D h x) :
    IsTWeight p k h x := by
  rcases hx with ⟨y, hy, rfl⟩
  have h1 := hD_wt (h - (p ^ (k + 1) : ℤ)) y hy
  rwa [sub_add_cancel] at h1

lemma IsTBoundary.isTCycle
    (hD_wt : ∀ h' x, IsTWeight p k h' x → IsTWeight p k (h' + (p ^ (k + 1) : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    {x : TowerMod R m (k + 1) N} (hx : IsTBoundary p k D h x) :
    IsTCycle p k D h x :=
  ⟨hx.isTWeight hD_wt, by rcases hx with ⟨y, _, rfl⟩; exact hD_sq y⟩

/-- The cohomology annihilator ideal `{r : R | IsTBoundary p k D h (r • z)}`. -/
def tCohomAnn (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (h : ℤ) (z : TowerMod R m (k + 1) N) : Ideal R where
  carrier := {r : R | IsTBoundary p k D h (r • z)}
  zero_mem' := by
    show IsTBoundary p k D h ((0 : R) • z)
    rw [zero_smul]
    exact IsTBoundary.zero
  add_mem' {a b} ha hb := by
    show IsTBoundary p k D h ((a + b) • z)
    rw [add_smul]
    exact ha.add hb
  smul_mem' c {a} ha := by
    show IsTBoundary p k D h ((c • a) • z)
    rw [smul_eq_mul, mul_smul]
    exact ha.smul c

@[simp] lemma mem_tCohomAnn (p k : ℕ) {N : Fin (k + 1) → ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (h : ℤ) (z : TowerMod R m (k + 1) N) {r : R} :
    r ∈ tCohomAnn p k D h z ↔ IsTBoundary p k D h (r • z) := Iff.rfl

end CycleBoundaryLemmas

end TCohomologyDefs

section TFieldExt

def retractTower {K L : Type*} [Field K] [Field L] [Algebra K L] {m k : ℕ} {N : Fin k → ℕ}
    (ρ : L →ₗ[K] K) (y : TowerMod L m k N) : TowerMod K m k N :=
  fun q => ρ (y q)

lemma retractTower_isTWeight {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} {h : ℤ} (ρ : L →ₗ[K] K)
    {y : TowerMod L m (k + 1) N} (hy : IsTWeight p k h y) :
    IsTWeight p k h (retractTower ρ y) := fun S I hne => by
  simp only [retractTower, hy S I hne, map_zero]

lemma retractTower_mulA {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m k : ℕ} {N : Fin k → ℕ} (a : SqZeroAlg K m) (y : TowerMod L m k N) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractTower ρ (TowerMod.mulA (SqZeroAlg.map φ a) y) =
        TowerMod.mulA a (retractTower ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [retractTower, TowerMod.mulA_apply, SqZeroAlg.map_coeff, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsmul : φ (a.coeff J) * y (S \ J, I) = (a.coeff J) • y (S \ J, I) := rfl
  rw [hsmul, map_smul, smul_eq_mul]

lemma retractTower_eps {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m k : ℕ} {N : Fin k → ℕ} (e : LayerIdx k N) (y : TowerMod L m k N) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractTower ρ (TowerMod.eps e y) = TowerMod.eps e (retractTower ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [retractTower, TowerMod.eps_apply]
  by_cases he : e ∈ I
  · rw [ite_eq_left he, ite_eq_left he]
    have hsmul : ((TowerMod.extSign e I : ℤ) : L) * y (S, I.erase e) =
        ((TowerMod.extSign e I : ℤ) : K) • y (S, I.erase e) := by
      show _ = φ ((TowerMod.extSign e I : ℤ) : K) * y (S, I.erase e)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [ite_eq_right he, ite_eq_right he, map_zero]

lemma retractTower_iota {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m k : ℕ} {N : Fin k → ℕ} (e : LayerIdx k N) (y : TowerMod L m k N) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractTower ρ (TowerMod.iota e y) = TowerMod.iota e (retractTower ρ y) := by
  intro _ ρ
  ext ⟨S, I⟩
  simp only [retractTower, TowerMod.iota_apply]
  by_cases he : e ∉ I
  · rw [ite_eq_left he, ite_eq_left he]
    have hsmul : ((TowerMod.extSign e I : ℤ) : L) * y (S, insert e I) =
        ((TowerMod.extSign e I : ℤ) : K) • y (S, insert e I) := by
      show _ = φ ((TowerMod.extSign e I : ℤ) : K) * y (S, insert e I)
      rw [map_intCast]
    rw [hsmul, map_smul, smul_eq_mul]
  · rw [ite_eq_right he, ite_eq_right he, map_zero]

lemma retractTower_towerDiff {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (τ : Fin (N (Fin.last k)) → K)
    (y : TowerMod L m (k + 1) N) :
    let _ : Algebra K L := φ.toAlgebra
    ∀ (ρ : L →ₗ[K] K),
      retractTower ρ
          (towerDiff p k hN (fun i a => φ (u i a)) (fun i => φ (τ i)) y) =
        towerDiff p k hN u τ (retractTower ρ y) := by
  intro _ ρ
  rw [towerDiff_apply, towerDiff_apply]
  ext ⟨S, I⟩
  simp only [retractTower, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_add]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    let v := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    have hv : (fun a => φ (v a)) =
        fun a => φ (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ a) := rfl
    rw [← hv, ← map_divPow φ v (p ^ (e.1 : ℕ))]
    have h1 := congrFun (retractTower_mulA φ (divPow v (p ^ (e.1 : ℕ))) (TowerMod.eps e y) ρ) (S, I)
    simpa only [retractTower, retractTower_eps φ e y ρ] using h1
  · refine Finset.sum_congr rfl fun i _ => ?_
    let v := u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩
    have hv : (fun a => φ (v a)) =
        fun a => φ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a) := rfl
    have hsmul :
        φ (τ i) * TowerMod.mulA ((divPow (fun a => φ (v a)) (p ^ k)) ^ (p - 1))
            (TowerMod.iota ⟨Fin.last k, i⟩ y) (S, I) =
          (τ i) • TowerMod.mulA ((divPow (fun a => φ (v a)) (p ^ k)) ^ (p - 1))
            (TowerMod.iota ⟨Fin.last k, i⟩ y) (S, I) := rfl
    rw [← hv, hsmul, map_smul, smul_eq_mul, ← map_divPow φ v (p ^ k), ← map_pow]
    congr 1
    have h2 := congrFun
      (retractTower_mulA φ ((divPow v (p ^ k)) ^ (p - 1)) (TowerMod.iota ⟨Fin.last k, i⟩ y) ρ)
      (S, I)
    simpa only [retractTower, retractTower_iota φ ⟨Fin.last k, i⟩ y ρ] using h2

lemma tHasNonzeroCohom_field_ext {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → K} {τ : Fin (N (Fin.last k)) → K} {h : ℤ}
    (hz : THasNonzeroCohom p k (towerDiff p k hN u τ) h) :
    THasNonzeroCohom p k
      (towerDiff p k hN (fun i a => φ (u i a)) (fun i => φ (τ i))) h := by
  let _ : Algebra K L := φ.toAlgebra
  rcases hz with ⟨x, hx_cyc, hx_nbdry⟩
  refine ⟨TowerMod.mapTower φ x, ?_, ?_⟩
  · refine ⟨mapTower_isTWeight φ hx_cyc.1, ?_⟩
    rw [← mapTower_towerDiff φ hN u τ x, hx_cyc.2, TowerMod.mapTower_zero]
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
    have hρ_retract : retractTower ρ (TowerMod.mapTower φ x) = x := by
      ext q
      simp only [retractTower, TowerMod.mapTower_apply]
      have hsmul : φ (x q) = (x q) • (1 : L) := by
        show φ (x q) = φ (x q) * 1
        rw [mul_one]
      rw [hsmul, map_smul, hρ1, smul_eq_mul, mul_one]
    apply hx_nbdry
    refine ⟨retractTower ρ y, retractTower_isTWeight ρ hy_wt, ?_⟩
    rw [← retractTower_towerDiff φ hN u τ y ρ, hy_eq, hρ_retract]

lemma tCohomVanishes_field_ext {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → K} {τ : Fin (N (Fin.last k)) → K} {h : ℤ}
    (hv : TCohomVanishes p k (towerDiff p k hN u τ) h) :
    TCohomVanishes p k
      (towerDiff p k hN (fun i a => φ (u i a)) (fun i => φ (τ i))) h := by
  let _ : Algebra K L := φ.toAlgebra
  intro x hx
  let b := Module.Basis.ofVectorSpace K L
  let S_supp := Finset.univ.biUnion fun q : Finset (Fin m) × Finset (LayerIdx (k + 1) N) =>
    (b.repr (x q)).support
  have hcyc : ∀ α, IsTCycle p k (towerDiff p k hN u τ) h (retractTower (b.coord α) x) := by
    intro α
    refine ⟨retractTower_isTWeight (b.coord α) hx.1, ?_⟩
    rw [← retractTower_towerDiff φ hN u τ x (b.coord α), hx.2]
    ext q; simp [retractTower]
  have hbdry : ∀ α, IsTBoundary p k (towerDiff p k hN u τ) h (retractTower (b.coord α) x) :=
    fun α => hv _ (hcyc α)
  let y_coeff := fun α => Classical.choose (hbdry α)
  have hy_spec : ∀ α, IsTWeight p k (h - (p ^ (k + 1) : ℤ)) (y_coeff α) ∧
      towerDiff p k hN u τ (y_coeff α) = retractTower (b.coord α) x :=
    fun α => Classical.choose_spec (hbdry α)
  refine ⟨∑ α ∈ S_supp, (b α) • TowerMod.mapTower φ (y_coeff α), ?_, ?_⟩
  · refine IsTWeight.sum S_supp _ fun α _ =>
      (mapTower_isTWeight φ (hy_spec α).1).smul (b α)
  · rw [map_sum]
    have hterm : ∀ α ∈ S_supp,
        towerDiff p k hN (fun i a => φ (u i a)) (fun i => φ (τ i))
          ((b α) • TowerMod.mapTower φ (y_coeff α)) =
          (b α) • TowerMod.mapTower φ (retractTower (b.coord α) x) := by
      intro α _
      rw [map_smul, ← mapTower_towerDiff φ hN u τ (y_coeff α), (hy_spec α).2]
    rw [Finset.sum_congr rfl hterm]
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TowerMod.mapTower_apply, retractTower,
      Module.Basis.coord_apply]
    have hsub : (b.repr (x q)).support ⊆ S_supp :=
      Finset.subset_biUnion_of_mem
        (fun q' : Finset (Fin m) × Finset (LayerIdx (k + 1) N) => (b.repr (x q')).support)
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

end TFieldExt

/-! ### Section 3: Abstract Cut Lemma (Lemma `lem:cut`(a)) -/

section TowerCut

variable {R R' : Type*} [CommRing R] [CommRing R'] {m k : ℕ} {N : Fin (k + 1) → ℕ}

lemma tower_exists_lift_of_surjective (π : R →+* R') (hπ : Function.Surjective π)
    {p : ℕ} {h : ℤ} {x' : TowerMod R' m (k + 1) N} (hx' : IsTWeight p k h x') :
    ∃ x : TowerMod R m (k + 1) N, IsTWeight p k h x ∧ TowerMod.mapTower π x = x' := by
  let x : TowerMod R m (k + 1) N := fun q =>
    if towerWeight p k q.1 q.2 = h then Classical.choose (hπ (x' q)) else 0
  refine ⟨x, ?_, ?_⟩
  · intro S I hne
    simp [x, hne]
  · ext ⟨S, I⟩
    simp only [TowerMod.mapTower_apply, x]
    split_ifs with hwt
    · exact Classical.choose_spec (hπ (x' (S, I)))
    · rw [map_zero, hx' S I hwt]

lemma tower_exists_smul_of_mapTower_eq_zero (π : R →+* R') (l : R)
    (hker : RingHom.ker π = Ideal.span {l})
    {p : ℕ} {h : ℤ} {x : TowerMod R m (k + 1) N} (hx : IsTWeight p k h x)
    (h0 : TowerMod.mapTower π x = 0) :
    ∃ y : TowerMod R m (k + 1) N, IsTWeight p k h y ∧ x = l • y := by
  have hdvd : ∀ q, ∃ r : R, x q = l * r := by
    intro q
    have hq : x q ∈ RingHom.ker π := by
      rw [RingHom.mem_ker]
      exact congrFun h0 q
    rw [hker, Ideal.mem_span_singleton] at hq
    exact hq
  let y : TowerMod R m (k + 1) N := fun q =>
    if towerWeight p k q.1 q.2 = h then Classical.choose (hdvd q) else 0
  refine ⟨y, ?_, ?_⟩
  · intro S I hne
    simp [y, hne]
  · ext ⟨S, I⟩
    simp only [Pi.smul_apply, smul_eq_mul, y]
    split_ifs with hwt
    · exact Classical.choose_spec (hdvd (S, I))
    · rw [mul_zero, hx S I hwt]

lemma tower_smul_cancel_of_regular (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    {x y : TowerMod R m (k + 1) N} (hxy : l • x = l • y) : x = y := by
  ext q
  have h1 : l * (x q - y q) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact congrFun hxy q
  exact sub_eq_zero.mp (hl_reg _ h1)

lemma tower_cut_vanishing
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l}) {p : ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (D' : TowerMod R' m (k + 1) N →ₗ[R'] TowerMod R' m (k + 1) N)
    (hD_wt : ∀ h' x, IsTWeight p k h' x → IsTWeight p k (h' + (p ^ (k + 1) : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, TowerMod.mapTower π (D x) = D' (TowerMod.mapTower π x))
    {h : ℤ}
    (hh : TCohomVanishes p k D h)
    (hhp : TCohomVanishes p k D (h + (p ^ (k + 1) : ℤ))) :
    TCohomVanishes p k D' h := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  intro x' hx'
  obtain ⟨x, hx_wt, hx_map⟩ := tower_exists_lift_of_surjective π hπ hx'.1
  have hDx_map : TowerMod.mapTower π (D x) = 0 := by
    rw [hcomm, hx_map, hx'.2]
  obtain ⟨w, hw_wt, hDx_eq⟩ :=
    tower_exists_smul_of_mapTower_eq_zero π l hker (hD_wt h x hx_wt) hDx_map
  have hDw : D w = 0 := by
    apply tower_smul_cancel_of_regular l hl_reg
    rw [smul_zero, ← map_smul, ← hDx_eq, hD_sq]
  have hw_bdry : IsTBoundary p k D (h + (p ^ (k + 1) : ℤ)) w := hhp w ⟨hw_wt, hDw⟩
  rcases hw_bdry with ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : IsTCycle p k D h (x - l • u) := by
    refine ⟨hx_wt.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDx_eq, hDu, sub_self]
  rcases hh (x - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  refine ⟨TowerMod.mapTower π y, mapTower_isTWeight π hy_wt, ?_⟩
  rw [← hcomm, hDy, TowerMod.mapTower_sub, TowerMod.mapTower_smul, hπl, zero_smul, sub_zero, hx_map]

lemma tower_cut_connecting_ann
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l}) {p : ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (D' : TowerMod R' m (k + 1) N →ₗ[R'] TowerMod R' m (k + 1) N)
    (hD_wt : ∀ h' x, IsTWeight p k h' x → IsTWeight p k (h' + (p ^ (k + 1) : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, TowerMod.mapTower π (D x) = D' (TowerMod.mapTower π x))
    {b : ℤ} {w z : TowerMod R m (k + 1) N}
    (hvan : TCohomVanishes p k D (b - (p ^ (k + 1) : ℤ)))
    (hz_wt : IsTWeight p k (b - (p ^ (k + 1) : ℤ)) z)
    (hDz : D z = l • w) :
    IsTCycle p k D' (b - (p ^ (k + 1) : ℤ)) (TowerMod.mapTower π z) ∧
      ∀ r : R, IsTBoundary p k D' (b - (p ^ (k + 1) : ℤ)) (π r • TowerMod.mapTower π z) ↔
        IsTBoundary p k D b (r • w) := by
  have hπl : π l = 0 := by
    have : l ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton l)
    exact RingHom.mem_ker.mp this
  refine ⟨⟨mapTower_isTWeight π hz_wt, ?_⟩, ?_⟩
  · rw [← hcomm, hDz, TowerMod.mapTower_smul, hπl, zero_smul]
  · intro r
    constructor
    · rintro ⟨y', hy'_wt, hDy'⟩
      obtain ⟨y, hy_wt, hy_map⟩ := tower_exists_lift_of_surjective π hπ hy'_wt
      have hDy_wt : IsTWeight p k (b - (p ^ (k + 1) : ℤ)) (D y) := by
        have h1 := hD_wt ((b - (p ^ (k + 1) : ℤ)) - (p ^ (k + 1) : ℤ)) y hy_wt
        rwa [sub_add_cancel] at h1
      have hdiff_wt : IsTWeight p k (b - (p ^ (k + 1) : ℤ)) (r • z - D y) :=
        (hz_wt.smul r).sub hDy_wt
      have hdiff_map : TowerMod.mapTower π (r • z - D y) = 0 := by
        rw [TowerMod.mapTower_sub, TowerMod.mapTower_smul, hcomm, hy_map, hDy', sub_self]
      obtain ⟨u, hu_wt, hu_eq⟩ :=
        tower_exists_smul_of_mapTower_eq_zero π l hker hdiff_wt hdiff_map
      refine ⟨u, hu_wt, ?_⟩
      apply tower_smul_cancel_of_regular l hl_reg
      rw [← map_smul, ← hu_eq, map_sub, map_smul, hDz, hD_sq, sub_zero, smul_comm]
    · rintro ⟨u, hu_wt, hDu⟩
      have hcyc : IsTCycle p k D (b - (p ^ (k + 1) : ℤ)) (r • z - l • u) := by
        refine ⟨(hz_wt.smul r).sub (hu_wt.smul l), ?_⟩
        rw [map_sub, map_smul, map_smul, hDz, hDu, smul_comm, sub_self]
      rcases hvan (r • z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
      refine ⟨TowerMod.mapTower π y, mapTower_isTWeight π hy_wt, ?_⟩
      rw [← hcomm, hDy, TowerMod.mapTower_sub, TowerMod.mapTower_smul, TowerMod.mapTower_smul,
        hπl, zero_smul, sub_zero]

lemma tower_cut_connecting_lift
    (π : R →+* R') (hπ : Function.Surjective π)
    (l : R) (hl_reg : ∀ r : R, l * r = 0 → r = 0)
    (hker : RingHom.ker π = Ideal.span {l}) {p : ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (D' : TowerMod R' m (k + 1) N →ₗ[R'] TowerMod R' m (k + 1) N)
    (hD_wt : ∀ h' x, IsTWeight p k h' x → IsTWeight p k (h' + (p ^ (k + 1) : ℤ)) (D x))
    (hD_sq : ∀ x, D (D x) = 0)
    (hcomm : ∀ x, TowerMod.mapTower π (D x) = D' (TowerMod.mapTower π x))
    {b : ℤ} {w : TowerMod R m (k + 1) N}
    (hvan : TCohomVanishes p k D (b - (p ^ (k + 1) : ℤ)))
    (hlw : IsTBoundary p k D b (l • w)) :
    ∃ z : TowerMod R m (k + 1) N,
      IsTWeight p k (b - (p ^ (k + 1) : ℤ)) z ∧
      D z = l • w ∧
      IsTCycle p k D' (b - (p ^ (k + 1) : ℤ)) (TowerMod.mapTower π z) ∧
      ∀ r : R, IsTBoundary p k D' (b - (p ^ (k + 1) : ℤ)) (π r • TowerMod.mapTower π z) ↔
        IsTBoundary p k D b (r • w) := by
  rcases hlw with ⟨z, hz_wt, hDz⟩
  have hann := tower_cut_connecting_ann π hπ l hl_reg hker D D' hD_wt hD_sq hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hDz, hann.1, hann.2⟩

lemma tower_cut_connecting_inj
    (π : R →+* R') (l : R) (hl_ker : π l = 0) {p : ℕ}
    (D : TowerMod R m (k + 1) N →ₗ[R] TowerMod R m (k + 1) N)
    (D' : TowerMod R' m (k + 1) N →ₗ[R'] TowerMod R' m (k + 1) N)
    (hcomm : ∀ x, TowerMod.mapTower π (D x) = D' (TowerMod.mapTower π x))
    {h : ℤ} {z w : TowerMod R m (k + 1) N}
    (hvan : TCohomVanishes p k D h)
    (hz : IsTWeight p k h z)
    (hDz : D z = l • w)
    (hnot : ¬ IsTBoundary p k D' h (TowerMod.mapTower π z)) :
    ¬ IsTBoundary p k D (h + (p ^ (k + 1) : ℤ)) w := by
  rintro ⟨u, hu_wt, hDu⟩
  rw [add_sub_cancel_right] at hu_wt
  have hcyc : IsTCycle p k D h (z - l • u) := by
    refine ⟨hz.sub (hu_wt.smul l), ?_⟩
    rw [map_sub, map_smul, hDz, hDu, sub_self]
  rcases hvan (z - l • u) hcyc with ⟨y, hy_wt, hDy⟩
  apply hnot
  refine ⟨TowerMod.mapTower π y, mapTower_isTWeight π hy_wt, ?_⟩
  rw [← hcomm, hDy, TowerMod.mapTower_sub, TowerMod.mapTower_smul, hl_ker, zero_smul, sub_zero]

end TowerCut

/-! ### Section 4: `g_k`-degree (`IsTGDeg` / `tGProj`) and `evalDropHom` lifts -/

section TowerGDeg

/-- Second grading `g_k = |I| + 2 * deg_poly` on `TowerMod (MvPolynomial (Fin d) K) m (k + 1) N`. -/
def IsTGDeg {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) : Prop :=
  ∀ S I e, (x (S, I)).coeff e ≠ 0 → I.card + 2 * (e.sum fun _ c => c) = g

/-- Projection onto the `g`-homogeneous component for `g_k = |I| + 2 * deg_poly`. -/
def tGProj {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    TowerMod (MvPolynomial (Fin d) K) m (k + 1) N :=
  fun q =>
    ∑ e ∈ (x q).support.filter (fun e => q.2.card + 2 * (e.sum fun _ c => c) = g),
      MvPolynomial.monomial e ((x q).coeff e)

@[simp] lemma tGProj_coeff {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ}
    (g : ℕ) (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N)
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) (e : Fin d →₀ ℕ) :
    (tGProj g x (S, I)).coeff e =
      if I.card + 2 * (e.sum fun _ c => c) = g then (x (S, I)).coeff e else 0 := by
  simp only [tGProj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hg : I.card + 2 * (e.sum fun _ c => c) = g
  · rw [ite_eq_left hg]
    by_cases hmem : e ∈ (x (S, I)).support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hg⟩) hnot
    · have h0 : (x (S, I)).coeff e = 0 := by
        simpa [Finsupp.mem_support_iff] using hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun hbe => hmem (hbe ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ e := fun hbe => hg (hbe ▸ (Finset.mem_filter.mp hb).2)
    simp [hne]

lemma tGProj_isTGDeg {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    IsTGDeg g (tGProj g x) := by
  intro S I e hne
  rw [tGProj_coeff] at hne
  by_contra h
  exact hne (ite_eq_right h)

lemma IsTGDeg.tGProj_eq {K : Type*} [CommRing K] {d m k g : ℕ} {N : Fin (k + 1) → ℕ}
    {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N} (hx : IsTGDeg g x) :
    tGProj g x = x := by
  ext ⟨S, I⟩ e
  rw [tGProj_coeff]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (hx S I e hne)

lemma tGProj_isTWeight {K : Type*} [CommRing K] {d m k p : ℕ} {N : Fin (k + 1) → ℕ}
    {h : ℤ} (g : ℕ) {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTWeight p k h x) :
    IsTWeight p k h (tGProj g x) := by
  intro S I hne
  ext e
  rw [tGProj_coeff, hx S I hne, poly_coeff_zero, ite_self]

lemma tGProj_zero {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ) :
    tGProj g (0 : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) = 0 := by
  ext ⟨S, I⟩ e; simp

lemma tGProj_add {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (x y : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    tGProj g (x + y) = tGProj g x + tGProj g y := by
  ext ⟨S, I⟩ e
  simp only [Pi.add_apply, poly_coeff_add, tGProj_coeff]
  by_cases h : I.card + 2 * (e.sum fun _ c => c) = g <;> simp [h]

lemma tGProj_sum {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} {ι : Type*}
    (g : ℕ) (s : Finset ι) (f : ι → TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    tGProj g (∑ i ∈ s, f i) = ∑ i ∈ s, tGProj g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tGProj_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tGProj_add, ih]

lemma exists_sum_tGProj {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ}
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    ∃ G : ℕ, x = ∑ g ∈ Finset.range G, tGProj g x := by
  let M : ℕ := Finset.univ.sup fun q : Finset (Fin m) × Finset (LayerIdx (k + 1) N) =>
    (x q).support.sup fun e => q.2.card + 2 * (e.sum fun _ c => c)
  refine ⟨M + 1, ?_⟩
  ext ⟨S, I⟩ e
  rw [Finset.sum_apply, MvPolynomial.coeff_sum]
  simp only [tGProj_coeff]
  by_cases h0 : (x (S, I)).coeff e = 0
  · rw [h0]
    symm
    refine Finset.sum_eq_zero fun g _ => by simp
  · have hmem_supp : e ∈ (x (S, I)).support := Finsupp.mem_support_iff.mpr h0
    have hle1 : I.card + 2 * (e.sum fun _ c => c) ≤
        (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ c => c)) :=
      Finset.le_sup (f := fun e' => I.card + 2 * (e'.sum fun _ c => c)) hmem_supp
    have hle2 : (x (S, I)).support.sup (fun e' => I.card + 2 * (e'.sum fun _ c => c)) ≤ M :=
      Finset.le_sup (f := fun q : Finset (Fin m) × Finset (LayerIdx (k + 1) N) =>
        (x q).support.sup fun e' => q.2.card + 2 * (e'.sum fun _ c => c))
        (Finset.mem_univ (S, I))
    have hlt : I.card + 2 * (e.sum fun _ c => c) < M + 1 :=
      Nat.lt_succ_of_le (le_trans hle1 hle2)
    rw [Finset.sum_eq_single (I.card + 2 * (e.sum fun _ c => c))]
    · simp
    · intro b _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot

lemma tGProj_mulA_C {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (a : SqZeroAlg K m) (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    TowerMod.mulA (SqZeroAlg.map MvPolynomial.C a) (tGProj g x) =
      tGProj g (TowerMod.mulA (SqZeroAlg.map MvPolynomial.C a) x) := by
  ext ⟨S, I⟩ e
  simp only [TowerMod.mulA_apply, SqZeroAlg.map_coeff, tGProj_coeff, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul]
  split_ifs with hg
  · rfl
  · simp

lemma tGProj_eps {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (e₀ : LayerIdx (k + 1) N) (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    TowerMod.eps e₀ (tGProj g x) = tGProj (g + 1) (TowerMod.eps e₀ x) := by
  ext ⟨S, I⟩ e
  simp only [TowerMod.eps_apply, tGProj_coeff]
  by_cases he : e₀ ∈ I
  · rw [ite_eq_left he, ite_eq_left he]
    have hsign : ((TowerMod.extSign e₀ I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((TowerMod.extSign e₀ I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, tGProj_coeff]
    have hcard : (I.erase e₀).card + 1 = I.card := Finset.card_erase_add_one he
    have hiff : (I.erase e₀).card + 2 * (e.sum fun _ c => c) = g ↔
        I.card + 2 * (e.sum fun _ c => c) = g + 1 := by omega
    by_cases h1 : (I.erase e₀).card + 2 * (e.sum fun _ c => c) = g
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), mul_zero]
  · rw [ite_eq_right he, ite_eq_right he, poly_coeff_zero, ite_self]

lemma tGProj_zero_eps {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ}
    (e₀ : LayerIdx (k + 1) N) (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    tGProj 0 (TowerMod.eps e₀ x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [tGProj_coeff, TowerMod.eps_apply, Pi.zero_apply, poly_coeff_zero]
  by_cases he : e₀ ∈ I
  · have hpos : 0 < I.card := Finset.card_pos.mpr ⟨e₀, he⟩
    have hne : I.card + 2 * (e.sum fun _ c => c) ≠ 0 := by omega
    rw [ite_eq_right hne]
  · rw [ite_eq_right he, poly_coeff_zero, ite_self]

lemma tGProj_iota_succ {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    (e₀ : LayerIdx (k + 1) N) (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    TowerMod.iota e₀ (tGProj (g + 1) x) = tGProj g (TowerMod.iota e₀ x) := by
  ext ⟨S, I⟩ e
  simp only [TowerMod.iota_apply, tGProj_coeff]
  by_cases he : e₀ ∉ I
  · rw [ite_eq_left he, ite_eq_left he]
    have hsign : ((TowerMod.extSign e₀ I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((TowerMod.extSign e₀ I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, tGProj_coeff]
    have hcard : (insert e₀ I).card = I.card + 1 := Finset.card_insert_of_notMem he
    have hiff : (insert e₀ I).card + 2 * (e.sum fun _ c => c) = g + 1 ↔
        I.card + 2 * (e.sum fun _ c => c) = g := by omega
    by_cases h1 : (insert e₀ I).card + 2 * (e.sum fun _ c => c) = g + 1
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), mul_zero]
  · rw [ite_eq_right he, ite_eq_right he, poly_coeff_zero, ite_self]

lemma iota_tGProj_zero {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ}
    (e₀ : LayerIdx (k + 1) N) (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    TowerMod.iota e₀ (tGProj 0 x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [TowerMod.iota_apply, Pi.zero_apply, poly_coeff_zero]
  by_cases he : e₀ ∉ I
  · rw [ite_eq_left he]
    have hsign : ((TowerMod.extSign e₀ I : ℤ) : MvPolynomial (Fin d) K) =
        MvPolynomial.C ((TowerMod.extSign e₀ I : ℤ) : K) := by rw [map_intCast]
    rw [hsign, MvPolynomial.coeff_C_mul, tGProj_coeff]
    have hpos : 0 < (insert e₀ I).card := Finset.card_pos.mpr ⟨e₀, Finset.mem_insert_self e₀ I⟩
    have hne : (insert e₀ I).card + 2 * (e.sum fun _ c => c) ≠ 0 := by omega
    rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right he, poly_coeff_zero]

lemma tGProj_smul_homog1 {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ} (g : ℕ)
    {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    l • tGProj g x = tGProj (g + 2) (l • x) := by
  ext ⟨S, I⟩ e
  simp only [Pi.smul_apply, smul_eq_mul, tGProj_coeff, MvPolynomial.coeff_mul]
  by_cases hg : I.card + 2 * (e.sum fun _ c => c) = g + 2
  · rw [ite_eq_left hg]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ c => c) = p.1.sum (fun _ c => c) + p.2.sum (fun _ c => c) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ c => c) = 1
    · have hg2 : I.card + 2 * (p.2.sum fun _ c => c) = g := by omega
      rw [ite_eq_left hg2]
    · rw [hl p.1 h1, zero_mul, zero_mul]
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ c => c) = p.1.sum (fun _ c => c) + p.2.sum (fun _ c => c) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : p.1.sum (fun _ c => c) = 1
    · have hg2 : I.card + 2 * (p.2.sum fun _ c => c) ≠ g := by omega
      rw [ite_eq_right hg2, mul_zero]
    · rw [hl p.1 h1, zero_mul]

lemma tGProj_lt_two_smul_homog1 {K : Type*} [CommRing K] {d m k : ℕ} {N : Fin (k + 1) → ℕ}
    {g : ℕ} (hg : g < 2) {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    tGProj g (l • x) = 0 := by
  ext ⟨S, I⟩ e
  simp only [tGProj_coeff, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, poly_coeff_zero]
  split_ifs with he
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : e.sum (fun _ c => c) = p.1.sum (fun _ c => c) + p.2.sum (fun _ c => c) := by
      rw [← hp, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have hne1 : p.1.sum (fun _ c => c) ≠ 1 := by omega
    rw [hl p.1 hne1, zero_mul]
  · rfl

lemma IsTGDeg.smul_homog1 {K : Type*} [CommRing K] {d m k g : ℕ} {N : Fin (k + 1) → ℕ}
    {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N} (hx : IsTGDeg g x) :
    IsTGDeg (g + 2) (l • x) := by
  rw [← hx.tGProj_eq, tGProj_smul_homog1 g hl x]
  exact tGProj_isTGDeg (g + 2) (l • x)

lemma tGProj_towerDiff {K : Type*} [CommRing K] {d m p k : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (g : ℕ) (u : Fin (N 0) → Fin m → K)
    (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ (tGProj g x) =
      tGProj (g + 1) (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [towerDiff_apply, towerDiff_apply, tGProj_add, tGProj_sum, tGProj_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    let v : Fin m → K := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    have hv : (fun a => (MvPolynomial.C (v a) : MvPolynomial (Fin d) K)) =
        fun a => MvPolynomial.C (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ a) := rfl
    rw [← hv, ← map_divPow MvPolynomial.C v (p ^ (e.1 : ℕ)), tGProj_eps, tGProj_mulA_C]
  · refine Finset.sum_congr rfl fun i _ => ?_
    let v : Fin m → K := u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩
    have hv : (fun a => (MvPolynomial.C (v a) : MvPolynomial (Fin d) K)) =
        fun a => MvPolynomial.C (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a) := rfl
    rw [← hv, ← map_divPow MvPolynomial.C v (p ^ k), ← map_pow]
    cases g with
    | zero =>
      rw [iota_tGProj_zero, TowerMod.mulA_zero_right, smul_zero,
        tGProj_lt_two_smul_homog1 (by omega : 0 + 1 < 2) (hτ i)]
    | succ g' =>
      rw [tGProj_iota_succ, tGProj_mulA_C, tGProj_smul_homog1 g' (hτ i)]

lemma tGProj_zero_towerDiff {K : Type*} [CommRing K] {d m p k : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K)
    (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) :
    tGProj 0 (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x) = 0 := by
  rw [towerDiff_apply, tGProj_add, tGProj_sum, tGProj_sum]
  have h1 : (∑ e : LayerIdx (k + 1) N,
      tGProj 0 (TowerMod.mulA
        (divPow (fun a => MvPolynomial.C (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ a))
          (p ^ (e.1 : ℕ)))
        (TowerMod.eps e x))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    let v : Fin m → K := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    have hv : (fun a => (MvPolynomial.C (v a) : MvPolynomial (Fin d) K)) =
        fun a => MvPolynomial.C (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ a) := rfl
    rw [← hv, ← map_divPow MvPolynomial.C v (p ^ (e.1 : ℕ)), ← tGProj_mulA_C,
      tGProj_zero_eps, TowerMod.mulA_zero_right]
  have h2 : (∑ i : Fin (N (Fin.last k)),
      tGProj 0 (τ i • TowerMod.mulA
        ((divPow (fun a => MvPolynomial.C
          (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a)) (p ^ k)) ^ (p - 1))
        (TowerMod.iota ⟨Fin.last k, i⟩ x))) = 0 := by
    refine Finset.sum_eq_zero fun i _ =>
      tGProj_lt_two_smul_homog1 (by omega : 0 < 2) (hτ i) _
  rw [h1, h2, add_zero]

lemma towerDiff_isTGDeg {K : Type*} [CommRing K] {d m p k g : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (u : Fin (N 0) → Fin m → K)
    (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N} (hx : IsTGDeg g x) :
    IsTGDeg (g + 1) (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x) := by
  rw [← hx.tGProj_eq, tGProj_towerDiff hN g u τ hτ x]
  exact tGProj_isTGDeg (g + 1) _

lemma renameRingEquiv_isTGDeg {K : Type*} [CommRing K] {d₁ d₂ m k g : ℕ} {N : Fin (k + 1) → ℕ}
    (e : Fin d₁ ≃ Fin d₂)
    {x : TowerMod (MvPolynomial (Fin d₁) K) m (k + 1) N} (hx : IsTGDeg g x) :
    IsTGDeg g (TowerMod.mapTower (renameRingEquiv K e).toRingHom x) := by
  intro S I deg hne
  simp only [TowerMod.mapTower_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    renameRingEquiv_coeff] at hne
  have h1 := hx S I (deg.mapDomain e.symm) hne
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h1

lemma evalZeroHom_isTGDeg {K : Type*} [CommRing K] {d m k g : ℕ} {N : Fin (k + 1) → ℕ}
    {x : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N} (hx : IsTGDeg g x) :
    IsTGDeg g (TowerMod.mapTower (evalZeroHom K d) x) := by
  intro S I e' hne
  simp only [TowerMod.mapTower_apply, evalZeroHom_coeff] at hne
  have h1 := hx S I (Finsupp.mapDomain Fin.succ e') hne
  rwa [mapDomain_succ_sum] at h1

lemma tGProj_isTBoundary {K : Type*} [CommRing K] {d m p k : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (g : ℕ) (u : Fin (N 0) → Fin m → K)
    (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {h : ℤ} {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h x) :
    IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h (tGProj g x) := by
  rcases hx with ⟨y, hy_wt, rfl⟩
  cases g with
  | zero =>
    rw [tGProj_zero_towerDiff hN u τ hτ y]
    exact IsTBoundary.zero
  | succ g' =>
    exact ⟨tGProj g' y, tGProj_isTWeight g' hy_wt, tGProj_towerDiff hN g' u τ hτ y⟩

lemma exists_gDeg_cycle_of_not_boundary {K : Type*} [CommRing K] {d m p k : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K)
    (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {h : ℤ} {z : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hz : IsTCycle p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h z)
    (hnb : ¬ IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h z) :
    ∃ g : ℕ,
      let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
      let z' := tGProj g z
      IsTCycle p k D h z' ∧
      IsTGDeg g z' ∧
      ¬ IsTBoundary p k D h z' ∧
      ∀ l : MvPolynomial (Fin d) K, IsPolyHomog 1 l →
        IsTBoundary p k D h (l • z) → IsTBoundary p k D h (l • z') := by
  let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
  obtain ⟨G, hsum⟩ := exists_sum_tGProj z
  have hex : ∃ g ∈ Finset.range G, ¬ IsTBoundary p k D h (tGProj g z) := by
    by_contra hall
    push Not at hall
    apply hnb
    rw [hsum]
    exact IsTBoundary.sum (Finset.range G) (fun g => tGProj g z) hall
  rcases hex with ⟨g, _, hg_nb⟩
  refine ⟨g, ?_, tGProj_isTGDeg g z, hg_nb, ?_⟩
  · refine ⟨tGProj_isTWeight g hz.1, ?_⟩
    show D (tGProj g z) = 0
    rw [tGProj_towerDiff hN g u τ hτ z, hz.2, tGProj_zero]
  · intro l hl hlb
    show IsTBoundary p k D h (l • tGProj g z)
    rw [tGProj_smul_homog1 g hl z]
    exact tGProj_isTBoundary hN (g + 2) u τ hτ hlb

lemma isTBoundary_mapTower_equiv_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → R} {τ : Fin (N (Fin.last k)) → R} {h : ℤ}
    {x : TowerMod R m (k + 1) N} :
    IsTBoundary p k (towerDiff p k hN (fun i a => e (u i a)) (fun i => e (τ i))) h
      (TowerMod.mapTower e.toRingHom x) ↔
    IsTBoundary p k (towerDiff p k hN u τ) h x := by
  have hcomp_l : ∀ z : TowerMod R m (k + 1) N,
      TowerMod.mapTower e.symm.toRingHom (TowerMod.mapTower e.toRingHom z) = z := by
    intro z; ext q; simp
  constructor
  · rintro ⟨y', hy'_wt, hDy'⟩
    refine ⟨TowerMod.mapTower e.symm.toRingHom y', mapTower_isTWeight _ hy'_wt, ?_⟩
    have h1 := mapTower_towerDiff e.symm.toRingHom (p := p) (k := k) hN
      (fun i a => e (u i a)) (fun i => e (τ i)) y'
    have hu : (fun i a => e.symm.toRingHom (e (u i a))) = u := by
      ext i a; exact e.symm_apply_apply (u i a)
    have hτ : (fun i => e.symm.toRingHom (e (τ i))) = τ := by
      ext i; exact e.symm_apply_apply (τ i)
    rw [hu, hτ] at h1
    rw [← h1, hDy', hcomp_l]
  · rintro ⟨y, hy_wt, hDy⟩
    refine ⟨TowerMod.mapTower e.toRingHom y, mapTower_isTWeight _ hy_wt, ?_⟩
    have h1 := mapTower_towerDiff e.toRingHom (p := p) (k := k) hN u τ y
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at h1
    rw [← h1, hDy]

lemma isTCycle_mapTower_equiv_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → R} {τ : Fin (N (Fin.last k)) → R} {h : ℤ}
    {x : TowerMod R m (k + 1) N} :
    IsTCycle p k (towerDiff p k hN (fun i a => e (u i a)) (fun i => e (τ i))) h
      (TowerMod.mapTower e.toRingHom x) ↔
    IsTCycle p k (towerDiff p k hN u τ) h x := by
  constructor
  · rintro ⟨hw, hD⟩
    refine ⟨?_, ?_⟩
    · have h1 := mapTower_isTWeight e.symm.toRingHom hw
      have h2 : TowerMod.mapTower e.symm.toRingHom (TowerMod.mapTower e.toRingHom x) = x := by
        ext q; simp
      rwa [h2] at h1
    · have h1 := congrArg (TowerMod.mapTower e.symm.toRingHom) hD
      have hcomm := mapTower_towerDiff e.toRingHom (p := p) (k := k) hN u τ x
      have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
      have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
      rw [hu, hτ] at hcomm
      rw [← hcomm] at h1
      have h2 : TowerMod.mapTower e.symm.toRingHom
          (TowerMod.mapTower e.toRingHom (towerDiff p k hN u τ x)) = towerDiff p k hN u τ x := by
        ext q; simp
      rw [h2, TowerMod.mapTower_zero] at h1
      exact h1
  · rintro ⟨hw, hD⟩
    refine ⟨mapTower_isTWeight e.toRingHom hw, ?_⟩
    have hcomm := mapTower_towerDiff e.toRingHom (p := p) (k := k) hN u τ x
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at hcomm
    rw [← hcomm, hD, TowerMod.mapTower_zero]

lemma tCohomVanishes_mapTower_equiv_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {m p k : ℕ} {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    {u : Fin (N 0) → Fin m → R} {τ : Fin (N (Fin.last k)) → R} {h : ℤ} :
    TCohomVanishes p k (towerDiff p k hN (fun i a => e (u i a)) (fun i => e (τ i))) h ↔
    TCohomVanishes p k (towerDiff p k hN u τ) h := by
  constructor
  · intro hS x hx
    exact (isTBoundary_mapTower_equiv_iff e hN).mp (hS _ ((isTCycle_mapTower_equiv_iff e hN).mpr hx))
  · intro hR x' hx'
    have hx_eq : TowerMod.mapTower e.toRingHom (TowerMod.mapTower e.symm.toRingHom x') = x' := by
      ext q; simp
    rw [← hx_eq] at hx' ⊢
    exact (isTBoundary_mapTower_equiv_iff e hN).mpr (hR _ ((isTCycle_mapTower_equiv_iff e hN).mp hx'))

lemma tower_cut_connecting_lift_gDeg {K : Type*} [CommRing K] {d m p k gw : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) [CharP K p] (hp : p.Prime)
    (u : Fin (N 0) → Fin m → K) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d + 1)) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {b : ℤ} {w : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N}
    (hgw : IsTGDeg gw w)
    (hvan : TCohomVanishes p k
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) (b - (p ^ (k + 1) : ℤ)))
    (hlw : IsTBoundary p k
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b
      ((MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w)) :
    let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
    let D' := towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
                (fun i => evalZeroHom K d (τ i))
    ∃ z : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N,
      IsTWeight p k (b - (p ^ (k + 1) : ℤ)) z ∧
      IsTGDeg (gw + 1) z ∧
      D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w ∧
      IsTCycle p k D' (b - (p ^ (k + 1) : ℤ)) (TowerMod.mapTower (evalZeroHom K d) z) ∧
      IsTGDeg (gw + 1) (TowerMod.mapTower (evalZeroHom K d) z) ∧
      ∀ r : MvPolynomial (Fin (d + 1)) K,
        IsTBoundary p k D' (b - (p ^ (k + 1) : ℤ))
          (evalZeroHom K d r • TowerMod.mapTower (evalZeroHom K d) z) ↔
          IsTBoundary p k D b (r • w) := by
  let _ : CharP (MvPolynomial (Fin (d + 1)) K) p := mvPoly_charP
  let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
  let D' := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) (fun i => evalZeroHom K d (τ i))
  rcases hlw with ⟨z₀, hz₀_wt, hDz₀⟩
  let z := tGProj (gw + 1) z₀
  have hz_wt : IsTWeight p k (b - (p ^ (k + 1) : ℤ)) z := tGProj_isTWeight (gw + 1) hz₀_wt
  have hz_g : IsTGDeg (gw + 1) z := tGProj_isTGDeg (gw + 1) z₀
  have hDz : D z = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w := by
    show D (tGProj (gw + 1) z₀) = _
    rw [tGProj_towerDiff hN (gw + 1) u τ hτ z₀, hDz₀]
    exact (hgw.smul_homog1 (IsPolyHomog.X (0 : Fin (d + 1)))).tGProj_eq
  have hcomm : ∀ x,
      TowerMod.mapTower (evalZeroHom K d) (D x) = D' (TowerMod.mapTower (evalZeroHom K d) x) := by
    intro x
    have h1 := mapTower_towerDiff (evalZeroHom K d) (p := p) (k := k) hN
      (fun i a => MvPolynomial.C (u i a)) τ x
    simpa only [evalZeroHom_C] using h1
  have hann := tower_cut_connecting_ann
    (evalZeroHom K d) (evalZeroHom_surjective K d)
    (MvPolynomial.X (0 : Fin (d + 1))) (mvPoly_X_regular (0 : Fin (d + 1)))
    (evalZeroHom_ker K d)
    D D'
    (fun h' x hx => towerDiff_isWeight hp.one_le hN _ _ hx)
    (fun x => towerDiff_sq hp hN _ _ x)
    hcomm hvan hz_wt hDz
  exact ⟨z, hz_wt, hz_g, hDz, hann.1, evalZeroHom_isTGDeg hz_g, hann.2⟩

lemma tower_evalDropHom_vanishing {K : Type*} [CommRing K] {m p k : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) [CharP K p] (hp : p.Prime)
    (u : Fin (N 0) → Fin m → K) :
    ∀ (d₀ r : ℕ) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K) (B : ℤ),
      (∀ h < B, TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h) →
      ∀ h < B - (p ^ (k + 1) : ℤ) * (d₀ : ℤ),
        TCohomVanishes p k
          (towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
            (fun i => evalDropHom K d₀ r (τ i))) h
  | 0, r, τ, B, hvan, h, hh => by
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hh
    let e := renameRingEquiv K (finCongr (zero_add r))
    have h1 := (tCohomVanishes_mapTower_equiv_iff e hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h)).mpr (hvan h hh)
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu] using h1
  | d₀ + 1, r, τ, B, hvan, h, hh => by
    let e := renameRingEquiv K (finCongr (Nat.succ_add d₀ r))
    let τ₁ : Fin (N (Fin.last k)) → MvPolynomial (Fin ((d₀ + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K :=
      fun i => evalZeroHom K (d₀ + r) (τ₁ i)
    have hvan₁ : ∀ h' < B, TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (tCohomVanishes_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
        ext i a; simp [e]
      simpa only [hu] using h1
    have hvan₂ : ∀ h' < B - (p ^ (k + 1) : ℤ), TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      let _ : CharP (MvPolynomial (Fin ((d₀ + r) + 1)) K) p := mvPoly_charP
      have hcomm : ∀ x, TowerMod.mapTower (evalZeroHom K (d₀ + r))
          (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
          towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂
            (TowerMod.mapTower (evalZeroHom K (d₀ + r)) x) := by
        intro x
        have h1 := mapTower_towerDiff (evalZeroHom K (d₀ + r)) (p := p) (k := k) hN
          (fun i a => MvPolynomial.C (u i a)) τ₁ x
        simpa only [evalZeroHom_C] using h1
      have hpk_pos : (0 : ℤ) ≤ (p ^ (k + 1) : ℤ) := by
        exact_mod_cast Nat.zero_le (p ^ (k + 1))
      exact tower_cut_vanishing
        (evalZeroHom K (d₀ + r)) (evalZeroHom_surjective K (d₀ + r))
        (MvPolynomial.X (0 : Fin ((d₀ + r) + 1))) (mvPoly_X_regular _)
        (evalZeroHom_ker K (d₀ + r)) _ _
        (fun _ _ hx => towerDiff_isWeight hp.one_le hN _ _ hx)
        (fun x => towerDiff_sq hp hN _ _ x)
        hcomm
        (hvan₁ h' (by linarith))
        (hvan₁ (h' + (p ^ (k + 1) : ℤ)) (by linarith))
    have hh' : h < (B - (p ^ (k + 1) : ℤ)) - (p ^ (k + 1) : ℤ) * (d₀ : ℤ) := by
      push_cast at hh; linarith
    have hrec := tower_evalDropHom_vanishing hN hp u d₀ r τ₂ (B - (p ^ (k + 1) : ℤ)) hvan₂ h hh'
    simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      τ₁, τ₂, e] using hrec

lemma tower_evalDropHom_connecting_lift {K : Type*} [CommRing K] {m p k : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) [CharP K p] (hp : p.Prime)
    (u : Fin (N 0) → Fin m → K) :
    ∀ (d₀ r : ℕ) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K) (b : ℤ)
      (w : TowerMod (MvPolynomial (Fin (d₀ + r)) K) m (k + 1) N),
      (∀ h < b, TCohomVanishes p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h) →
      IsTCycle p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (d₀ + r)), (i : ℕ) < d₀ →
        IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (d₀ + r)) K) • w)) →
      let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
      let D' := towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
                  (fun i => evalDropHom K d₀ r (τ i))
      ∃ w' : TowerMod (MvPolynomial (Fin r) K) m (k + 1) N,
        IsTCycle p k D' (b - (p ^ (k + 1) : ℤ) * (d₀ : ℤ)) w' ∧
        ∀ f : MvPolynomial (Fin (d₀ + r)) K,
          IsTBoundary p k D' (b - (p ^ (k + 1) : ℤ) * (d₀ : ℤ))
            (evalDropHom K d₀ r f • w') ↔
            IsTBoundary p k D b (f • w)
  | 0, r, τ, b, w, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    let e := renameRingEquiv K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨TowerMod.mapTower e.toRingHom w, ?_, ?_⟩
    · have h1 := (isTCycle_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [TowerMod.mapTower_smul] at h1
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | d₀ + 1, r, τ, b, w, hvan, hw_cyc, hkill => by
    dsimp only
    let e := renameRingEquiv K (finCongr (Nat.succ_add d₀ r))
    let τ₁ : Fin (N (Fin.last k)) → MvPolynomial (Fin ((d₀ + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K :=
      fun i => evalZeroHom K (d₀ + r) (τ₁ i)
    let w₁ : TowerMod (MvPolynomial (Fin ((d₀ + r) + 1)) K) m (k + 1) N :=
      TowerMod.mapTower e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hvan₁ : ∀ h' < b, TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (tCohomVanishes_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : IsTBoundary p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((d₀ + r) + 1)) : MvPolynomial (Fin ((d₀ + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((d₀ + 1) + r)) :
          MvPolynomial (Fin ((d₀ + 1) + r)) K) • w)).mpr hk0
      rw [TowerMod.mapTower_smul] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((d₀ + 1) + r))) =
          MvPolynomial.X (0 : Fin ((d₀ + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    let _ : CharP (MvPolynomial (Fin ((d₀ + r) + 1)) K) p := mvPoly_charP
    have hcomm : ∀ x, TowerMod.mapTower (evalZeroHom K (d₀ + r))
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂
          (TowerMod.mapTower (evalZeroHom K (d₀ + r)) x) := by
      intro x
      have h1 := mapTower_towerDiff (evalZeroHom K (d₀ + r)) (p := p) (k := k) hN
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [evalZeroHom_C] using h1
    have hpk_pos : (0 : ℤ) < (p ^ (k + 1) : ℤ) := by
      exact_mod_cast pow_pos hp.pos (k + 1)
    have hvan_bp : TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p ^ (k + 1) : ℤ)) :=
      hvan₁ (b - (p ^ (k + 1) : ℤ)) (by linarith)
    obtain ⟨z₁, _, _, hw₂_cyc, hw₂_ann⟩ := tower_cut_connecting_lift
      (evalZeroHom K (d₀ + r)) (evalZeroHom_surjective K (d₀ + r))
      (MvPolynomial.X (0 : Fin ((d₀ + r) + 1))) (mvPoly_X_regular _)
      (evalZeroHom_ker K (d₀ + r)) _ _
      (fun _ _ hx => towerDiff_isWeight hp.one_le hN _ _ hx)
      (fun x => towerDiff_sq hp hN _ _ x)
      hcomm hvan_bp hkill0
    let w₂ : TowerMod (MvPolynomial (Fin (d₀ + r)) K) m (k + 1) N :=
      TowerMod.mapTower (evalZeroHom K (d₀ + r)) z₁
    have hvan₂ : ∀ h' < b - (p ^ (k + 1) : ℤ), TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact tower_cut_vanishing
        (evalZeroHom K (d₀ + r)) (evalZeroHom_surjective K (d₀ + r))
        (MvPolynomial.X (0 : Fin ((d₀ + r) + 1))) (mvPoly_X_regular _)
        (evalZeroHom_ker K (d₀ + r)) _ _
        (fun _ _ hx => towerDiff_isWeight hp.one_le hN _ _ hx)
        (fun x => towerDiff_sq hp hN _ _ x)
        hcomm
        (hvan₁ h' (by linarith))
        (hvan₁ (h' + (p ^ (k + 1) : ℤ)) (by linarith))
    have hkill₂ : ∀ (j : Fin (d₀ + r)), (j : ℕ) < d₀ →
        IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂)
          (b - (p ^ (k + 1) : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (d₀ + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (d₀ + r)) K) =
          evalZeroHom K (d₀ + r) (MvPolynomial.X j.succ) :=
        (evalZeroHom_X_succ K (d₀ + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((d₀ + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((d₀ + 1) + r)) K) • w)).mpr hki
      rw [TowerMod.mapTower_smul] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, renameRingEquiv_X]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_ann⟩ :=
      tower_evalDropHom_connecting_lift hN hp u d₀ r τ₂ (b - (p ^ (k + 1) : ℤ)) w₂
        hvan₂ hw₂_cyc hkill₂
    have hb_eq :
        (b - (p ^ (k + 1) : ℤ)) - (p ^ (k + 1) : ℤ) * (d₀ : ℤ) =
          b - (p ^ (k + 1) : ℤ) * ((d₀ + 1 : ℕ) : ℤ) := by
      push_cast; ring
    refine ⟨w', ?_, ?_⟩
    · rw [← hb_eq]
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (evalZeroHom K (d₀ + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [TowerMod.mapTower_smul] at h3
      have h3' : IsTBoundary p k
          (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) b (e.toRingHom f • w₁) ↔
          IsTBoundary p k
            (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')

lemma tower_evalDropHom_connecting_lift_gDeg {K : Type*} [CommRing K] {m p k : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) [CharP K p] (hp : p.Prime)
    (u : Fin (N 0) → Fin m → K) :
    ∀ (d₀ r gw : ℕ) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K),
      (∀ i, IsPolyHomog 1 (τ i)) → ∀ (b : ℤ)
      (w : TowerMod (MvPolynomial (Fin (d₀ + r)) K) m (k + 1) N),
      IsTGDeg gw w →
      (∀ h < b, TCohomVanishes p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h) →
      IsTCycle p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (d₀ + r)), (i : ℕ) < d₀ →
        IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (d₀ + r)) K) • w)) →
      let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
      let D' := towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
                  (fun i => evalDropHom K d₀ r (τ i))
      ∃ w' : TowerMod (MvPolynomial (Fin r) K) m (k + 1) N,
        IsTCycle p k D' (b - (p ^ (k + 1) : ℤ) * (d₀ : ℤ)) w' ∧
        IsTGDeg (gw + d₀) w' ∧
        ∀ f : MvPolynomial (Fin (d₀ + r)) K,
          IsTBoundary p k D' (b - (p ^ (k + 1) : ℤ) * (d₀ : ℤ))
            (evalDropHom K d₀ r f • w') ↔
            IsTBoundary p k D b (f • w)
  | 0, r, gw, τ, _, b, w, hgw, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
    let e := renameRingEquiv K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨TowerMod.mapTower e.toRingHom w, ?_,
      renameRingEquiv_isTGDeg (finCongr (zero_add r)) hgw, ?_⟩
    · have h1 := (isTCycle_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [TowerMod.mapTower_smul] at h1
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | d₀ + 1, r, gw, τ, hτ, b, w, hgw, hvan, hw_cyc, hkill => by
    dsimp only
    let e := renameRingEquiv K (finCongr (Nat.succ_add d₀ r))
    let τ₁ : Fin (N (Fin.last k)) → MvPolynomial (Fin ((d₀ + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K :=
      fun i => evalZeroHom K (d₀ + r) (τ₁ i)
    let w₁ : TowerMod (MvPolynomial (Fin ((d₀ + r) + 1)) K) m (k + 1) N :=
      TowerMod.mapTower e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hτ₁ : ∀ i, IsPolyHomog 1 (τ₁ i) := fun i =>
      renameRingEquiv_isPolyHomog (finCongr (Nat.succ_add d₀ r)) (hτ i)
    have hτ₂ : ∀ i, IsPolyHomog 1 (τ₂ i) := fun i => evalZeroHom_isPolyHomog (hτ₁ i)
    have hgw₁ : IsTGDeg gw w₁ := renameRingEquiv_isTGDeg (finCongr (Nat.succ_add d₀ r)) hgw
    have hvan₁ : ∀ h' < b, TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (tCohomVanishes_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : IsTBoundary p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((d₀ + r) + 1)) : MvPolynomial (Fin ((d₀ + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((d₀ + 1) + r)) :
          MvPolynomial (Fin ((d₀ + 1) + r)) K) • w)).mpr hk0
      rw [TowerMod.mapTower_smul] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((d₀ + 1) + r))) =
          MvPolynomial.X (0 : Fin ((d₀ + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    have hpk_pos : (0 : ℤ) < (p ^ (k + 1) : ℤ) := by
      exact_mod_cast pow_pos hp.pos (k + 1)
    have hvan_bp : TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p ^ (k + 1) : ℤ)) :=
      hvan₁ (b - (p ^ (k + 1) : ℤ)) (by linarith)
    obtain ⟨z₁, _, _, _, hw₂_cyc, hw₂_g, hw₂_ann⟩ :=
      tower_cut_connecting_lift_gDeg hN hp u τ₁ hτ₁ hgw₁ hvan_bp hkill0
    let w₂ : TowerMod (MvPolynomial (Fin (d₀ + r)) K) m (k + 1) N :=
      TowerMod.mapTower (evalZeroHom K (d₀ + r)) z₁
    let _ : CharP (MvPolynomial (Fin ((d₀ + r) + 1)) K) p := mvPoly_charP
    have hcomm : ∀ x, TowerMod.mapTower (evalZeroHom K (d₀ + r))
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂
          (TowerMod.mapTower (evalZeroHom K (d₀ + r)) x) := by
      intro x
      have h1 := mapTower_towerDiff (evalZeroHom K (d₀ + r)) (p := p) (k := k) hN
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [evalZeroHom_C] using h1
    have hvan₂ : ∀ h' < b - (p ^ (k + 1) : ℤ), TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact tower_cut_vanishing
        (evalZeroHom K (d₀ + r)) (evalZeroHom_surjective K (d₀ + r))
        (MvPolynomial.X (0 : Fin ((d₀ + r) + 1))) (mvPoly_X_regular _)
        (evalZeroHom_ker K (d₀ + r)) _ _
        (fun _ _ hx => towerDiff_isWeight hp.one_le hN _ _ hx)
        (fun x => towerDiff_sq hp hN _ _ x)
        hcomm
        (hvan₁ h' (by linarith))
        (hvan₁ (h' + (p ^ (k + 1) : ℤ)) (by linarith))
    have hkill₂ : ∀ (j : Fin (d₀ + r)), (j : ℕ) < d₀ →
        IsTBoundary p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₂)
          (b - (p ^ (k + 1) : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (d₀ + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (d₀ + r)) K) =
          evalZeroHom K (d₀ + r) (MvPolynomial.X j.succ) :=
        (evalZeroHom_X_succ K (d₀ + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((d₀ + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((d₀ + 1) + r)) K) • w)).mpr hki
      rw [TowerMod.mapTower_smul] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, renameRingEquiv_X]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_g, hw'_ann⟩ :=
      tower_evalDropHom_connecting_lift_gDeg hN hp u d₀ r (gw + 1) τ₂ hτ₂
        (b - (p ^ (k + 1) : ℤ)) w₂ hw₂_g hvan₂ hw₂_cyc hkill₂
    have hb_eq :
        (b - (p ^ (k + 1) : ℤ)) - (p ^ (k + 1) : ℤ) * (d₀ : ℤ) =
          b - (p ^ (k + 1) : ℤ) * ((d₀ + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hg_eq : (gw + 1) + d₀ = gw + (d₀ + 1) := by omega
    refine ⟨w', ?_, hg_eq ▸ hw'_g, ?_⟩
    · rw [← hb_eq]
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (evalZeroHom K (d₀ + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := isTBoundary_mapTower_equiv_iff e hN (p := p) (k := k)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [TowerMod.mapTower_smul] at h3
      have h3' : IsTBoundary p k
          (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁) b (e.toRingHom f • w₁) ↔
          IsTBoundary p k
            (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')

end TowerGDeg

/-! ### Section 5: `tower_prime_fiber` (Lemma `lem:cut`(b) via `BoundedFreeComplex` + `lemma4_local`) -/

section TowerPrimeFiber

def towerBasisVec {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (q : Finset (Fin m) × Finset (LayerIdx (k + 1) N)) : TowerMod R m (k + 1) N :=
  fun q' => if q' = q then 1 else 0

lemma mapTower_towerBasisVec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (q : Finset (Fin m) × Finset (LayerIdx (k + 1) N)) :
    TowerMod.mapTower φ (towerBasisVec q) = towerBasisVec q := by
  ext q'
  simp only [TowerMod.mapTower_apply, towerBasisVec]
  split_ifs <;> simp

abbrev towerStrandIdx (m p k : ℕ) (N : Fin (k + 1) → ℕ) (r i : ℕ) : Type :=
  { q : Finset (Fin m) × Finset (LayerIdx (k + 1) N) //
      towerWeight p k q.1 q.2 = (r : ℤ) + (i : ℤ) * (p ^ (k + 1) : ℤ) }

def embedTowerStrand {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (p r i : ℕ) (v : towerStrandIdx m p k N r i → R) : TowerMod R m (k + 1) N :=
  fun q =>
    if hq : towerWeight p k q.1 q.2 = (r : ℤ) + (i : ℤ) * (p ^ (k + 1) : ℤ) then
      v ⟨q, hq⟩
    else 0

def projTowerStrand {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (p r i : ℕ) (x : TowerMod R m (k + 1) N) : towerStrandIdx m p k N r i → R :=
  fun q => x q.1

lemma embedTowerStrand_isTWeight {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (p r i : ℕ) (v : towerStrandIdx m p k N r i → R) :
    IsTWeight p k ((r : ℤ) + (i : ℤ) * (p ^ (k + 1) : ℤ)) (embedTowerStrand p r i v) := by
  intro S I hne
  simp [embedTowerStrand, hne]

lemma projTowerStrand_embedTowerStrand {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (p r i : ℕ) (v : towerStrandIdx m p k N r i → R) :
    projTowerStrand p r i (embedTowerStrand p r i v) = v := by
  ext ⟨q, hq⟩
  simp [projTowerStrand, embedTowerStrand, hq]

lemma embedTowerStrand_projTowerStrand {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (p r i : ℕ) {x : TowerMod R m (k + 1) N}
    (hx : IsTWeight p k ((r : ℤ) + (i : ℤ) * (p ^ (k + 1) : ℤ)) x) :
    embedTowerStrand p r i (projTowerStrand p r i x) = x := by
  ext ⟨S, I⟩
  simp only [embedTowerStrand, projTowerStrand]
  split_ifs with hq
  · rfl
  · exact (hx S I hq).symm

lemma embedTowerStrand_eq_sum {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (p r i : ℕ) (v : towerStrandIdx m p k N r i → R) :
    embedTowerStrand p r i v =
      ∑ q : towerStrandIdx m p k N r i, v q • towerBasisVec q.1 := by
  ext q'
  rw [Finset.sum_apply]
  simp only [embedTowerStrand, Pi.smul_apply, smul_eq_mul, towerBasisVec]
  by_cases hq' : towerWeight p k q'.1 q'.2 = (r : ℤ) + (i : ℤ) * (p ^ (k + 1) : ℤ)
  · rw [dite_eq_left hq']
    rw [Finset.sum_eq_single (⟨q', hq'⟩ : towerStrandIdx m p k N r i)]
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

def towerStrandMatrix {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (hN : Antitone N) (p r : ℕ) (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R)
    (i : ℕ) :
    Matrix (towerStrandIdx m p k N r (i + 1)) (towerStrandIdx m p k N r i) R :=
  fun q₁ q₂ => towerDiff p k hN u τ (towerBasisVec q₂.1) q₁.1

lemma towerStrandMatrix_mulVec {R : Type*} [CommRing R] {m p k r : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (hp : 1 ≤ p)
    (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R) (i : ℕ)
    (v : towerStrandIdx m p k N r i → R) :
    embedTowerStrand p r (i + 1) (towerStrandMatrix hN p r u τ i *ᵥ v) =
      towerDiff p k hN u τ (embedTowerStrand p r i v) := by
  have hwt : IsTWeight p k ((r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p ^ (k + 1) : ℤ))
      (towerDiff p k hN u τ (embedTowerStrand p r i v)) := by
    have h1 := towerDiff_isWeight hp hN u τ (embedTowerStrand_isTWeight p r i v)
    have heq :
        (r : ℤ) + (i : ℤ) * (p ^ (k + 1) : ℤ) + (p ^ (k + 1) : ℤ) =
          (r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p ^ (k + 1) : ℤ) := by
      push_cast; ring
    rwa [heq] at h1
  rw [← embedTowerStrand_projTowerStrand p r (i + 1) hwt]
  congr 1
  ext q₁
  rw [Matrix.mulVec, dotProduct, projTowerStrand, embedTowerStrand_eq_sum p r i v, map_sum,
      Finset.sum_apply]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- `BoundedFreeComplex` for a weight-congruence strand of `TowerMod`, valid for ALL primes `p`
    (including `p = 2`). -/
def towerStrandComplex {R : Type*} [CommRing R] {m p k : ℕ} [CharP R p]
    (hp : p.Prime) {N : Fin (k + 1) → ℕ} (hN : Antitone N) (r : ℕ)
    (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R) :
    BoundedFreeComplex R where
  bound := 2 * m + p ^ (k + 1) * Fintype.card (LayerIdx (k + 1) N)
  idx i := towerStrandIdx m p k N r i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun ⟨⟨S, I⟩, hwt⟩ => by
    dsimp only at hwt
    have hle := towerWeight_le_bound p k S I
    have hpk1 : (1 : ℤ) ≤ (p ^ (k + 1) : ℤ) := by
      exact_mod_cast Nat.one_le_pow (k + 1) p hp.pos
    have hmul : (i : ℤ) ≤ (i : ℤ) * (p ^ (k + 1) : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg i) hpk1
    have hbound : (2 * m + p ^ (k + 1) * Fintype.card (LayerIdx (k + 1) N) : ℤ) < (i : ℤ) := by
      exact_mod_cast hi
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    linarith⟩
  d i := towerStrandMatrix hN p r u τ i
  d_sq i := by
    ext q₀ q₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    let v : towerStrandIdx m p k N r i → R := fun q => if q = q₂ then 1 else 0
    have hemb : embedTowerStrand p r i v = towerBasisVec q₂.1 := by
      ext q'
      simp only [embedTowerStrand, towerBasisVec, v]
      by_cases hq' : q' = q₂.1
      · subst hq'
        rw [dite_eq_left q₂.2, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hq']
        split_ifs with hw hsub
        · exact absurd (congrArg Subtype.val hsub) hq'
        · rfl
        · rfl
    have h0 : towerDiff p k hN u τ (towerDiff p k hN u τ (embedTowerStrand p r i v)) = 0 :=
      towerDiff_sq hp hN u τ _
    rw [← towerStrandMatrix_mulVec hN hp.one_le u τ i v,
        ← towerStrandMatrix_mulVec hN hp.one_le u τ (i + 1)] at h0
    have h0' := congrFun (congrArg (projTowerStrand p r (i + 2)) h0) q₀
    rw [projTowerStrand_embedTowerStrand, projTowerStrand] at h0'
    change (towerStrandMatrix hN p r u τ (i + 1) *ᵥ
      (towerStrandMatrix hN p r u τ i *ᵥ v)) q₀ = 0 at h0'
    rw [Matrix.mulVec_mulVec] at h0'
    rw [← h0', Matrix.mulVec, dotProduct, Finset.sum_eq_single q₂]
    · simp [v, Matrix.mul_apply]
    · intro b _ hne; simp [v, hne]
    · intro hnot; exact absurd (Finset.mem_univ q₂) hnot

lemma towerStrandComplex_map_d {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m p k : ℕ} [CharP R p] (hp : p.Prime) {N : Fin (k + 1) → ℕ} (hN : Antitone N) (r : ℕ)
    (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R) (i : ℕ) :
    ((towerStrandComplex hp hN r u τ).map φ).d i =
      towerStrandMatrix hN p r (fun j a => φ (u j a)) (fun j => φ (τ j)) i := by
  ext q₁ q₂
  change φ (towerDiff p k hN u τ (towerBasisVec q₂.1) q₁.1) =
    towerDiff p k hN (fun j a => φ (u j a)) (fun j => φ (τ j)) (towerBasisVec q₂.1) q₁.1
  have h1 := congrFun (mapTower_towerDiff φ (p := p) (k := k) hN u τ (towerBasisVec q₂.1)) q₁.1
  simpa only [TowerMod.mapTower_apply, mapTower_towerBasisVec] using h1

/-- Lemma `lem:cut`(b) (`tower_prime_fiber`):
    For a weight-`h` cycle `z` whose cohomology annihilator `tCohomAnn` is contained in a prime
    ideal `P`, the tower complex over the residue field `κ(P)` has nonzero cohomology in weight `h`.
    Works uniformly for all primes `p` (including `p = 2`). -/
theorem tower_prime_fiber {R : Type*} [CommRing R] {m p k : ℕ} [CharP R p]
    (hp : p.Prime) {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → R) (τ : Fin (N (Fin.last k)) → R)
    (h : ℤ) (z : TowerMod R m (k + 1) N)
    (hz : IsTCycle p k (towerDiff p k hN u τ) h z)
    (P : Ideal R) [P.IsPrime]
    (hAnn : tCohomAnn p k (towerDiff p k hN u τ) h z ≤ P) :
    let ψ : R →+* IsLocalRing.ResidueField (Localization.AtPrime P) :=
      (IsLocalRing.residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P))
    THasNonzeroCohom p k
      (towerDiff p k hN (fun i a => ψ (u i a)) (fun i => ψ (τ i))) h := by
  intro ψ
  have hh_nonneg : 0 ≤ h := by
    by_contra hlt
    push Not at hlt
    have hz0 : z = 0 := eq_zero_of_isTWeight_neg hp.two_le hlt hz.1
    have h1mem : (1 : R) ∈ P := by
      apply hAnn
      rw [mem_tCohomAnn, one_smul, hz0]
      exact IsTBoundary.zero
    exact (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h1mem isUnit_one)
  have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = h.toNat % (p ^ (k + 1)) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : ℕ, k₀ = h.toNat / (p ^ (k + 1)) := ⟨_, rfl⟩
  have hh_eq : h = (r : ℤ) + (k₀ : ℤ) * (p ^ (k + 1) : ℤ) := by
    have hdiv : r + k₀ * (p ^ (k + 1)) = h.toNat := by
      rw [hr_def, hk₀_def]
      have := Nat.div_add_mod h.toNat (p ^ (k + 1))
      linarith
    have hto : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh_nonneg
    have hdivZ : (r : ℤ) + (k₀ : ℤ) * (p ^ (k + 1) : ℤ) = (h.toNat : ℤ) := by
      exact_mod_cast hdiv
    linarith
  let C : BoundedFreeComplex R := towerStrandComplex hp hN r u τ
  let ι : R →+* Localization.AtPrime P := algebraMap R (Localization.AtPrime P)
  let C_loc : BoundedFreeComplex (Localization.AtPrime P) := C.map ι
  have hloc : C_loc.HasNonzeroH k₀ := by
    let x₀ : towerStrandIdx m p k N r k₀ → R := projTowerStrand p r k₀ z
    have hz_wt : IsTWeight p k ((r : ℤ) + (k₀ : ℤ) * (p ^ (k + 1) : ℤ)) z := hh_eq ▸ hz.1
    have hx₀_emb : embedTowerStrand p r k₀ x₀ = z := embedTowerStrand_projTowerStrand p r k₀ hz_wt
    have hx₀_cyc : towerStrandMatrix hN p r u τ k₀ *ᵥ x₀ = 0 := by
      have h1 := towerStrandMatrix_mulVec hN hp.one_le u τ k₀ x₀
      rw [hx₀_emb, hz.2] at h1
      have h2 := congrArg (projTowerStrand p r (k₀ + 1)) h1
      rw [projTowerStrand_embedTowerStrand] at h2
      exact h2
    let x_loc : towerStrandIdx m p k N r k₀ → Localization.AtPrime P := fun q => ι (x₀ q)
    refine ⟨x_loc, ?_, ?_⟩
    · change (towerStrandMatrix hN p r u τ k₀).map ι *ᵥ (fun q => ι (x₀ q)) = 0
      rw [BoundedFreeComplex.matrix_map_mulVec, hx₀_cyc]
      ext q; simp
    · intro hbdry
      cases k₀ with
      | zero =>
        change x_loc = 0 at hbdry
        have hzero : ∀ q : towerStrandIdx m p k N r 0,
            ∃ s : P.primeCompl, (s : R) * x₀ q = 0 := by
          intro q
          have hq : ι (x₀ q) = 0 := congrFun hbdry q
          exact (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp hq
        let sq : towerStrandIdx m p k N r 0 → P.primeCompl := fun q => Classical.choose (hzero q)
        have hsq : ∀ q, (sq q : R) * x₀ q = 0 := fun q => Classical.choose_spec (hzero q)
        let s : P.primeCompl := ∏ q : towerStrandIdx m p k N r 0, sq q
        have hsz : (s : R) • z = 0 := by
          rw [← hx₀_emb]
          ext q'
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, embedTowerStrand]
          split_ifs with hq'
          · let q : towerStrandIdx m p k N r 0 := ⟨q', hq'⟩
            have hmem : q ∈ (Finset.univ : Finset (towerStrandIdx m p k N r 0)) := Finset.mem_univ q
            have hprod : (s : R) =
                (sq q : R) * ∏ q'' ∈ Finset.univ.erase q, (sq q'' : R) := by
              change P.primeCompl.subtype (∏ q'' : towerStrandIdx m p k N r 0, sq q'') = _
              rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
              rfl
            rw [hprod, mul_right_comm, hsq q, zero_mul]
          · rw [mul_zero]
        have hsmem : (s : R) ∈ P := by
          apply hAnn
          rw [mem_tCohomAnn, hsz]
          exact IsTBoundary.zero
        exact s.2 hsmem
      | succ k' =>
        rcases hbdry with ⟨y_loc_raw, hy_loc_raw⟩
        let y_loc : towerStrandIdx m p k N r k' → Localization.AtPrime P := y_loc_raw
        have hy_loc : (towerStrandMatrix hN p r u τ k').map ι *ᵥ y_loc = x_loc := hy_loc_raw
        have hsurj : ∀ q : towerStrandIdx m p k N r k',
            ∃ p_q : R × P.primeCompl, y_loc q * ι p_q.2 = ι p_q.1 :=
          fun q => IsLocalization.surj P.primeCompl (y_loc q)
        let num : towerStrandIdx m p k N r k' → R := fun q => (Classical.choose (hsurj q)).1
        let den : towerStrandIdx m p k N r k' → P.primeCompl := fun q => (Classical.choose (hsurj q)).2
        have hspec : ∀ q, y_loc q * ι (den q) = ι (num q) :=
          fun q => Classical.choose_spec (hsurj q)
        let t : P.primeCompl := ∏ q : towerStrandIdx m p k N r k', den q
        let y_R : towerStrandIdx m p k N r k' → R := fun q =>
          num q * ∏ q' ∈ Finset.univ.erase q, (den q' : R)
        have hy_R_map : ∀ q, ι (y_R q) = ι (t : R) * y_loc q := by
          intro q
          have hmem : q ∈ (Finset.univ : Finset (towerStrandIdx m p k N r k')) := Finset.mem_univ q
          have ht : (t : R) = (den q : R) * ∏ q' ∈ Finset.univ.erase q, (den q' : R) := by
            change P.primeCompl.subtype (∏ q' : towerStrandIdx m p k N r k', den q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          simp only [y_R, map_mul, ht]
          calc ι (num q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R))
              = (y_loc q * ι (den q)) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) := by
                rw [hspec q]
            _ = ι (den q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) * y_loc q := by ring
        have hdiff_zero : ∀ q₁ : towerStrandIdx m p k N r (k' + 1),
            ∃ s_q : P.primeCompl,
              (s_q : R) * ((towerStrandMatrix hN p r u τ k' *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
          intro q₁
          apply (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp
          rw [map_sub, map_mul]
          have h1 : ι ((towerStrandMatrix hN p r u τ k' *ᵥ y_R) q₁) =
              ((towerStrandMatrix hN p r u τ k').map ι *ᵥ (fun q => ι (y_R q))) q₁ := by
            rw [BoundedFreeComplex.matrix_map_mulVec]
          rw [h1]
          have h2 : (fun q => ι (y_R q)) = ι (t : R) • y_loc := by
            ext q; exact hy_R_map q
          rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have h3 : ((towerStrandMatrix hN p r u τ k').map ι *ᵥ y_loc) q₁ = x_loc q₁ :=
            congrFun hy_loc q₁
          rw [h3]
          exact sub_self _
        let sq : towerStrandIdx m p k N r (k' + 1) → P.primeCompl :=
          fun q₁ => Classical.choose (hdiff_zero q₁)
        have hsq : ∀ q₁, (sq q₁ : R) *
            ((towerStrandMatrix hN p r u τ k' *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 :=
          fun q₁ => Classical.choose_spec (hdiff_zero q₁)
        let s : P.primeCompl := ∏ q₁ : towerStrandIdx m p k N r (k' + 1), sq q₁
        have hsy : towerStrandMatrix hN p r u τ k' *ᵥ ((s : R) • y_R) =
            ((s * t : P.primeCompl) : R) • x₀ := by
          ext q₁
          rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              Submonoid.coe_mul]
          have hmem : q₁ ∈ (Finset.univ : Finset (towerStrandIdx m p k N r (k' + 1))) :=
            Finset.mem_univ q₁
          have hs : (s : R) = (sq q₁ : R) * ∏ q' ∈ Finset.univ.erase q₁, (sq q' : R) := by
            change P.primeCompl.subtype (∏ q' : towerStrandIdx m p k N r (k' + 1), sq q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          have heq0 : (s : R) *
              ((towerStrandMatrix hN p r u τ k' *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
            rw [hs, mul_right_comm, hsq q₁, zero_mul]
          rw [mul_sub, sub_eq_zero] at heq0
          rw [heq0, mul_assoc]
        have hbdry_R : IsTBoundary p k (towerDiff p k hN u τ) h
            (((s * t : P.primeCompl) : R) • z) := by
          refine ⟨embedTowerStrand p r k' ((s : R) • y_R), ?_, ?_⟩
          · have hw := embedTowerStrand_isTWeight p r k' ((s : R) • y_R)
            have heq : (r : ℤ) + (k' : ℤ) * (p ^ (k + 1) : ℤ) = h - (p ^ (k + 1) : ℤ) := by
              rw [hh_eq]; push_cast; ring
            rwa [heq] at hw
          · rw [← towerStrandMatrix_mulVec hN hp.one_le u τ k' ((s : R) • y_R), hsy]
            ext q'
            simp only [embedTowerStrand, Pi.smul_apply, smul_eq_mul]
            rw [← hx₀_emb]
            simp only [embedTowerStrand]
            split_ifs <;> simp
        have hst_mem : ((s * t : P.primeCompl) : R) ∈ P := hAnn hbdry_R
        exact (s * t).2 hst_mem
  have hres : (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).HasNonzeroH k₀ :=
    lemma4_local C_loc k₀ hloc
  have hmap_eq : ∀ i,
      (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d i =
        towerStrandMatrix hN p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) i := by
    intro i
    have h1 := towerStrandComplex_map_d ψ hp hN r u τ i
    rw [← h1]
    ext q₁ q₂
    rfl
  rcases hres with ⟨v_raw, hv_cyc_raw, hv_nb⟩
  let v : towerStrandIdx m p k N r k₀ → IsLocalRing.ResidueField (Localization.AtPrime P) := v_raw
  have hv_cyc :
      towerStrandMatrix hN p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k₀ *ᵥ v = 0 := by
    rw [← hmap_eq k₀]
    exact hv_cyc_raw
  refine ⟨embedTowerStrand p r k₀ v, ?_, ?_⟩
  · refine ⟨hh_eq.symm ▸ embedTowerStrand_isTWeight p r k₀ v, ?_⟩
    rw [← towerStrandMatrix_mulVec hN hp.one_le _ _ k₀ v, hv_cyc]
    ext q; simp [embedTowerStrand]
  · rintro ⟨y_res, hy_wt, hDy⟩
    apply hv_nb
    cases k₀ with
    | zero =>
      have hneg : h - (p ^ (k + 1) : ℤ) < 0 := by
        rw [hh_eq]
        have hr_lt : r < p ^ (k + 1) := hr_def ▸ Nat.mod_lt _ hpk1_pos
        simp only [Nat.cast_zero, zero_mul, add_zero]
        linarith [show (r : ℤ) < (p ^ (k + 1) : ℤ) from Int.ofNat_lt.mpr hr_lt]
      have hy0 : y_res = 0 := eq_zero_of_isTWeight_neg hp.two_le hneg hy_wt
      rw [hy0, map_zero] at hDy
      change v = 0
      have h1 := congrArg (projTowerStrand p r 0) hDy.symm
      rw [projTowerStrand_embedTowerStrand] at h1
      exact h1
    | succ k' =>
      have hy_wt' : IsTWeight p k ((r : ℤ) + (k' : ℤ) * (p ^ (k + 1) : ℤ)) y_res := by
        have heq : h - (p ^ (k + 1) : ℤ) = (r : ℤ) + (k' : ℤ) * (p ^ (k + 1) : ℤ) := by
          rw [hh_eq]; push_cast; ring
        rwa [← heq]
      refine ⟨projTowerStrand p r k' y_res, ?_⟩
      change (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d k' *ᵥ
        projTowerStrand p r k' y_res = v
      rw [hmap_eq k']
      have h1 := towerStrandMatrix_mulVec hN hp.one_le
        (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k' (projTowerStrand p r k' y_res)
      rw [embedTowerStrand_projTowerStrand p r k' hy_wt', hDy] at h1
      have h2 := congrArg (projTowerStrand p r (k' + 1)) h1
      rw [projTowerStrand_embedTowerStrand, projTowerStrand_embedTowerStrand] at h2
      exact h2

end TowerPrimeFiber

/-! ### Section 6: Lemma `lem:transfer` (Zero-Shift Bigrading Transfer) & Top-Layer Non-Boundary -/

section ZeroShiftTransfer

/-- Combined `J`-degree `towerWeight p k S I + p^{k+1} * (|I| + 2 * deg_poly)` on
    `TowerMod (MvPolynomial (Fin d) K) m (k + 1) N`. -/
def IsTJDeg (K : Type*) [CommRing K] (p k : ℕ) (J : ℤ) {d m : ℕ} {N : Fin (k + 1) → ℕ}
    (x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) : Prop :=
  ∀ S I e, (x (S, I)).coeff e ≠ 0 →
    towerWeight p k S I + (p ^ (k + 1) : ℤ) * ((I.card + 2 * (e.sum fun _ c => c) : ℕ) : ℤ) = J

/-- `jPrevWeight p k S I = towerWeight p k S I + p^{k+1} * |I| = 2|S| + ∑_{e ∈ I} (2 p^{k+1} - 2 p^{e.1})`
    on `TowerMod R m (k + 1) N`. -/
def jPrevWeight (p k : ℕ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) : ℤ :=
  towerWeight p k S I + (p ^ (k + 1) : ℤ) * (I.card : ℤ)

/-- Homogeneity with respect to `jPrevWeight p k` on `TowerMod R m (k + 1) N`. -/
def IsJPrevWeight {R : Type*} [CommRing R] (p k : ℕ) (J : ℤ) {m : ℕ} {N : Fin (k + 1) → ℕ}
    (x : TowerMod R m (k + 1) N) : Prop :=
  ∀ S I, jPrevWeight p k S I ≠ J → x (S, I) = 0

lemma IsTJDeg.zero (K : Type*) [CommRing K] (p k : ℕ) (J : ℤ) {d m : ℕ} {N : Fin (k + 1) → ℕ} :
    IsTJDeg K p k J (0 : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N) := fun S I e h => by
  simp at h

lemma IsTJDeg.add {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ} {d m : ℕ} {N : Fin (k + 1) → ℕ}
    {x y : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTJDeg K p k J x) (hy : IsTJDeg K p k J y) :
    IsTJDeg K p k J (x + y) := by
  intro S I e hne
  simp only [Pi.add_apply, poly_coeff_add] at hne
  by_cases hx0 : (x (S, I)).coeff e = 0
  · rw [hx0, zero_add] at hne
    exact hy S I e hne
  · exact hx S I e hx0

lemma IsTJDeg.sub {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ} {d m : ℕ} {N : Fin (k + 1) → ℕ}
    {x y : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTJDeg K p k J x) (hy : IsTJDeg K p k J y) :
    IsTJDeg K p k J (x - y) := by
  intro S I e hne
  simp only [Pi.sub_apply, poly_coeff_sub] at hne
  by_cases hx0 : (x (S, I)).coeff e = 0
  · rw [hx0, zero_sub, neg_ne_zero] at hne
    exact hy S I e hne
  · exact hx S I e hx0

lemma IsTJDeg.sum {K : Type*} [CommRing K] {ι : Type*} {p k : ℕ} {J : ℤ} {d m : ℕ}
    {N : Fin (k + 1) → ℕ} (s : Finset ι)
    (f : ι → TowerMod (MvPolynomial (Fin d) K) m (k + 1) N)
    (hf : ∀ i ∈ s, IsTJDeg K p k J (f i)) :
    IsTJDeg K p k J (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsTJDeg.zero K p k J
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsTJDeg.smul_homog1 {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ} {d m : ℕ}
    {N : Fin (k + 1) → ℕ} {l : MvPolynomial (Fin d) K} (hl : IsPolyHomog 1 l)
    {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N} (hx : IsTJDeg K p k J x) :
    IsTJDeg K p k (J + 2 * (p ^ (k + 1) : ℤ)) (l • x) := by
  intro S I e hne
  simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul] at hne
  have hex : ∃ q ∈ Finset.antidiagonal e, l.coeff q.1 * (x (S, I)).coeff q.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨⟨a, b⟩, hab, hmul⟩
  have h1 : a.sum (fun _ c => c) = 1 := by
    by_contra hne1
    exact hmul (by rw [hl a hne1, zero_mul])
  have hx0 : (x (S, I)).coeff b ≠ 0 := fun h0 => hmul (by rw [h0, mul_zero])
  have hJ := hx S I b hx0
  have he : e.sum (fun _ c => c) = a.sum (fun _ c => c) + b.sum (fun _ c => c) := by
    rw [← Finset.mem_antidiagonal.mp hab, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [he, h1]
  push_cast at hJ ⊢
  linarith

lemma isTJDeg_of_isTWeight_isTGDeg {K : Type*} [CommRing K] {p k : ℕ} {h : ℤ} {g d m : ℕ}
    {N : Fin (k + 1) → ℕ} {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hxw : IsTWeight p k h x) (hxg : IsTGDeg g x) :
    IsTJDeg K p k (h + (p ^ (k + 1) : ℤ) * (g : ℤ)) x := by
  intro S I e hne
  have hSI : x (S, I) ≠ 0 := fun h0 => hne (by rw [h0, poly_coeff_zero])
  have hw : towerWeight p k S I = h := by
    by_contra hne'
    exact hSI (hxw S I hne')
  have hg : I.card + 2 * (e.sum fun _ c => c) = g := hxg S I e hne
  rw [hw, hg]

lemma isTWeight_tGProj_of_isTJDeg {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ} {g d m : ℕ}
    {N : Fin (k + 1) → ℕ} {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTJDeg K p k J x) :
    IsTWeight p k (J - (p ^ (k + 1) : ℤ) * (g : ℤ)) (tGProj g x) := by
  intro S I hne
  ext e
  rw [tGProj_coeff, poly_coeff_zero]
  split_ifs with hg
  · by_contra hne'
    have hJ := hx S I e hne'
    rw [hg] at hJ
    exact hne (by linarith)
  · rfl

lemma rename_succ_isTJDeg {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ} {d m : ℕ}
    {N : Fin (k + 1) → ℕ} {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTJDeg K p k J x) :
    IsTJDeg K p k J (TowerMod.mapTower (MvPolynomial.rename (R := K) Fin.succ).toRingHom x) := by
  intro S I e hne
  simp only [TowerMod.mapTower_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hne
  by_cases he : ∀ i ∈ e.support, i ≠ 0
  · let e' : Fin d →₀ ℕ := e.comapDomain Fin.succ (Fin.succ_injective d).injOn
    have hmap : Finsupp.mapDomain Fin.succ e' = e := by
      ext i
      refine Fin.cases ?_ ?_ i
      · rw [mapDomain_succ_zero]
        by_contra h0
        have hmem : (0 : Fin (d + 1)) ∈ e.support := Finsupp.mem_support_iff.mpr (Ne.symm h0)
        exact he 0 hmem rfl
      · intro j
        rw [mapDomain_succ_succ, Finsupp.comapDomain_apply]
    have hcoeff :
        (MvPolynomial.rename Fin.succ (x (S, I))).coeff e = (x (S, I)).coeff e' := by
      rw [← hmap, MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective d)]
    rw [hcoeff] at hne
    have hJ := hx S I e' hne
    rw [← hmap, mapDomain_succ_sum]
    exact hJ
  · push Not at he
    rcases he with ⟨i, hi, rfl⟩
    exfalso
    apply hne
    have hsupp : ∀ e' ∈ (x (S, I)).support,
        Finsupp.mapDomain Fin.succ e' ≠ e := by
      intro e' _ heq
      have he0 : e 0 = 0 := by rw [← heq]; exact mapDomain_succ_zero e'
      exact (Finsupp.mem_support_iff.mp hi) he0
    conv_lhs => rw [MvPolynomial.as_sum (p := x (S, I))]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e' he' => ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right (hsupp e' he')]

lemma evalZeroHom_isTJDeg {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ} {d m : ℕ}
    {N : Fin (k + 1) → ℕ} {x : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N}
    (hx : IsTJDeg K p k J x) :
    IsTJDeg K p k J (TowerMod.mapTower (evalZeroHom K d) x) := by
  intro S I e' hne
  simp only [TowerMod.mapTower_apply, evalZeroHom_coeff] at hne
  have hJ := hx S I (Finsupp.mapDomain Fin.succ e') hne
  rwa [mapDomain_succ_sum] at hJ

lemma towerDiff_isTJDeg {K : Type*} [CommRing K] {p k : ℕ} (hp : 1 ≤ p) {J : ℤ} {d m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K)
    (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K) (hτ : ∀ i, IsPolyHomog 1 (τ i))
    {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hx : IsTJDeg K p k J x) :
    IsTJDeg K p k (J + 2 * (p ^ (k + 1) : ℤ))
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x) := by
  intro S I e hne
  obtain ⟨G, hsum⟩ := exists_sum_tGProj x
  have hDsum : towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x =
      ∑ g ∈ Finset.range G,
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ (tGProj g x) := by
    conv_lhs => rw [hsum, map_sum]
  rw [hDsum, Finset.sum_apply, MvPolynomial.coeff_sum] at hne
  have hex : ∃ g ∈ Finset.range G,
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ (tGProj g x) (S, I)).coeff e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨g, _, hg⟩
  have hwt := towerDiff_isWeight hp hN
    (fun i a => MvPolynomial.C (u i a)) τ (isTWeight_tGProj_of_isTJDeg (g := g) hx)
  have hgd := towerDiff_isTGDeg (p := p) hN u τ hτ (tGProj_isTGDeg g x)
  have hJ := isTJDeg_of_isTWeight_isTGDeg hwt hgd S I e hg
  have heq : (J - (p ^ (k + 1) : ℤ) * (g : ℤ) + (p ^ (k + 1) : ℤ)) +
      (p ^ (k + 1) : ℤ) * ((g + 1 : ℕ) : ℤ) = J + 2 * (p ^ (k + 1) : ℤ) := by
    push_cast; ring
  rwa [heq] at hJ

/-- Lemma `lem:transfer`(a): Zero-shift bigrading transfer on `C^{(k+1)}`. -/
theorem zero_shift_transfer_a {K : Type*} [Field K] {d m p k : ℕ} [CharP K p]
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin d) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i)) (b : ℤ)
    (hvan : ∀ h : ℤ, h < b →
      TCohomVanishes p k (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ) h)
    {J : ℤ} (hJb : J < b)
    {x : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N}
    (hxJ : IsTJDeg K p k J x)
    (hxcyc : towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x = 0) :
    ∃ y : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N,
      IsTJDeg K p k (J - 2 * (p ^ (k + 1) : ℤ)) y ∧
      towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ y = x := by
  let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
  obtain ⟨G, hsum⟩ := exists_sum_tGProj x
  have hpiece : ∀ g : ℕ, ∃ yg : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N,
      IsTJDeg K p k (J - 2 * (p ^ (k + 1) : ℤ)) yg ∧ D yg = tGProj g x := by
    intro g
    have hcyc_g : IsTCycle p k D (J - (p ^ (k + 1) : ℤ) * (g : ℤ)) (tGProj g x) := by
      refine ⟨isTWeight_tGProj_of_isTJDeg (g := g) hxJ, ?_⟩
      show D (tGProj g x) = 0
      rw [tGProj_towerDiff hN g u τ hτ x, hxcyc, tGProj_zero]
    have hlt_b : J - (p ^ (k + 1) : ℤ) * (g : ℤ) < b := by
      have hnonneg : (0 : ℤ) ≤ (p ^ (k + 1) : ℤ) * (g : ℤ) := by positivity
      linarith
    rcases hvan _ hlt_b (tGProj g x) hcyc_g with ⟨wg, hwg_wt, hDwg⟩
    cases g with
    | zero =>
      have h0 : tGProj 0 x = 0 := by
        rw [← (tGProj_isTGDeg 0 x).tGProj_eq, ← hDwg, tGProj_zero_towerDiff hN u τ hτ wg]
      exact ⟨0, IsTJDeg.zero K p k _, by rw [map_zero, h0]⟩
    | succ g' =>
      refine ⟨tGProj g' wg, ?_, ?_⟩
      · have hwt' := tGProj_isTWeight g' hwg_wt
        have heq :
            (J - (p ^ (k + 1) : ℤ) * ((g' + 1 : ℕ) : ℤ) - (p ^ (k + 1) : ℤ)) +
              (p ^ (k + 1) : ℤ) * (g' : ℤ) = J - 2 * (p ^ (k + 1) : ℤ) := by
          push_cast; ring
        rw [← heq]
        exact isTJDeg_of_isTWeight_isTGDeg hwt' (tGProj_isTGDeg g' wg)
      · show D (tGProj g' wg) = tGProj (g' + 1) x
        rw [tGProj_towerDiff hN g' u τ hτ wg, hDwg, (tGProj_isTGDeg (g' + 1) x).tGProj_eq]
  choose yg hygJ hDyg using hpiece
  refine ⟨∑ g ∈ Finset.range G, yg g, IsTJDeg.sum (Finset.range G) yg fun g _ => hygJ g, ?_⟩
  rw [map_sum]
  conv_rhs => rw [hsum]
  exact Finset.sum_congr rfl fun g _ => hDyg g

private lemma coeff_X_zero_mul {K : Type*} [CommRing K] (d : ℕ)
    (f : MvPolynomial (Fin (d + 1)) K) (e : Fin (d + 1) →₀ ℕ) :
    (MvPolynomial.X (0 : Fin (d + 1)) * f).coeff (Finsupp.single (0 : Fin (d + 1)) 1 + e) =
      f.coeff e := by
  rw [MvPolynomial.X, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single_of_mem (Finsupp.single (0 : Fin (d + 1)) 1, e)
    (Finset.mem_antidiagonal.mpr rfl)]
  · rw [MvPolynomial.coeff_monomial]
    simp only [↓reduceIte, one_mul]
  · rintro ⟨a, b⟩ hab hne
    rw [MvPolynomial.coeff_monomial]
    split_ifs with ha
    · exfalso; apply hne
      rw [Finset.mem_antidiagonal] at hab
      subst ha
      exact Prod.ext rfl (add_left_cancel hab)
    · simp only [zero_mul]

/-- One `evalZeroHom` step for the zero-shift bigrading transfer. -/
private lemma zero_shift_transfer_evalZeroStep {K : Type*} [CommRing K] {d m p k : ℕ}
    [CharP K p] (hp : p.Prime) {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → K) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d + 1)) K)
    (hτ : ∀ i, IsPolyHomog 1 (τ i)) (b : ℤ)
    (hstep : ∀ J < b, ∀ x : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N,
      IsTJDeg K p k J x →
      towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x = 0 →
      ∃ y : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N,
        IsTJDeg K p k (J - 2 * (p ^ (k + 1) : ℤ)) y ∧
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ y = x) :
    ∀ J < b, ∀ x' : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N,
      IsTJDeg K p k J x' →
      towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) (fun i => evalZeroHom K d (τ i)) x' = 0 →
      ∃ y' : TowerMod (MvPolynomial (Fin d) K) m (k + 1) N,
        IsTJDeg K p k (J - 2 * (p ^ (k + 1) : ℤ)) y' ∧
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) (fun i => evalZeroHom K d (τ i)) y' = x' := by
  let _ : CharP (MvPolynomial (Fin (d + 1)) K) p := mvPoly_charP
  let D := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
  let D' := towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) (fun i => evalZeroHom K d (τ i))
  have hcomm : ∀ z, TowerMod.mapTower (evalZeroHom K d) (D z) =
      D' (TowerMod.mapTower (evalZeroHom K d) z) := by
    intro z
    have h1 := mapTower_towerDiff (evalZeroHom K d) (p := p) (k := k) hN
      (fun i a => MvPolynomial.C (u i a)) τ z
    simpa only [evalZeroHom_C] using h1
  have hX0_eval : evalZeroHom K d (MvPolynomial.X (0 : Fin (d + 1))) = 0 :=
    evalZeroHom_X_zero K d
  intro J hJb x' hx'J hx'cyc
  let x := TowerMod.mapTower (MvPolynomial.rename (R := K) Fin.succ).toRingHom x'
  have hxJ : IsTJDeg K p k J x := rename_succ_isTJDeg hx'J
  have hx_map : TowerMod.mapTower (evalZeroHom K d) x = x' := by
    funext q
    exact evalZeroHom_rename_succ K d (x' q)
  have hDx_map : TowerMod.mapTower (evalZeroHom K d) (D x) = 0 := by
    rw [hcomm, hx_map, hx'cyc]
  have hdvd : ∀ q, ∃ r : MvPolynomial (Fin (d + 1)) K,
      D x q = MvPolynomial.X (0 : Fin (d + 1)) * r := by
    intro q
    have hq : D x q ∈ RingHom.ker (evalZeroHom K d) := by
      rw [RingHom.mem_ker]
      exact congrFun hDx_map q
    rw [evalZeroHom_ker, Ideal.mem_span_singleton] at hq
    exact hq
  let w : TowerMod (MvPolynomial (Fin (d + 1)) K) m (k + 1) N :=
    fun q => Classical.choose (hdvd q)
  have hDx_eq : D x = (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • w := by
    funext q
    exact Classical.choose_spec (hdvd q)
  have hDxJ : IsTJDeg K p k (J + 2 * (p ^ (k + 1) : ℤ)) (D x) :=
    towerDiff_isTJDeg hp.one_le hN u τ hτ hxJ
  have hwJ : IsTJDeg K p k J w := by
    intro S I e hne
    have hDx_coeff : (D x (S, I)).coeff (Finsupp.single (0 : Fin (d + 1)) 1 + e) ≠ 0 := by
      have hq := congrFun hDx_eq (S, I)
      rw [Pi.smul_apply, smul_eq_mul] at hq
      rw [hq, coeff_X_zero_mul]
      exact hne
    have hJ1 := hDxJ S I (Finsupp.single (0 : Fin (d + 1)) 1 + e) hDx_coeff
    have hsum_e : (Finsupp.single (0 : Fin (d + 1)) 1 + e).sum (fun _ c => c) =
        1 + e.sum (fun _ c => c) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [hsum_e] at hJ1
    push_cast at hJ1 ⊢
    linear_combination hJ1
  have hDw : D w = 0 := by
    apply tower_smul_cancel_of_regular (MvPolynomial.X (0 : Fin (d + 1))) (mvPoly_X_regular _)
    rw [smul_zero, ← map_smul, ← hDx_eq]
    exact towerDiff_sq hp hN _ _ x
  obtain ⟨u_lift, huJ, hDu⟩ := hstep J hJb w hwJ hDw
  have hsubJ : IsTJDeg K p k J
      (x - (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • u_lift) := by
    refine hxJ.sub ?_
    have h1 := huJ.smul_homog1
      (IsPolyHomog.X (K := K) (0 : Fin (d + 1)))
    have heq : J - 2 * (p ^ (k + 1) : ℤ) + 2 * (p ^ (k + 1) : ℤ) = J := by ring
    rwa [heq] at h1
  have hsubcyc : D (x - (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K) • u_lift) = 0 := by
    rw [map_sub, map_smul, hDx_eq, hDu, sub_self]
  obtain ⟨y, hyJ, hDy⟩ := hstep J hJb _ hsubJ hsubcyc
  refine ⟨TowerMod.mapTower (evalZeroHom K d) y, evalZeroHom_isTJDeg hyJ, ?_⟩
  show D' (TowerMod.mapTower (evalZeroHom K d) y) = x'
  rw [← hcomm, hDy, TowerMod.mapTower_sub, TowerMod.mapTower_smul, hX0_eval, zero_smul, sub_zero,
      hx_map]

private lemma renameRingEquiv_isTJDeg {K : Type*} [CommRing K] {p k : ℕ} {J : ℤ}
    {d₁ d₂ m : ℕ} {N : Fin (k + 1) → ℕ} (e : Fin d₁ ≃ Fin d₂)
    {x : TowerMod (MvPolynomial (Fin d₁) K) m (k + 1) N} (hx : IsTJDeg K p k J x) :
    IsTJDeg K p k J (TowerMod.mapTower (renameRingEquiv K e).toRingHom x) := by
  intro S I deg hne
  simp only [TowerMod.mapTower_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    renameRingEquiv_coeff] at hne
  have h1 := hx S I (deg.mapDomain e.symm) hne
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h1

private lemma renameRingEquiv_symm_toRingHom (K : Type*) [CommRing K] {σ τ : Type*} (e : σ ≃ τ) :
    (renameRingEquiv K e).symm.toRingHom = (renameRingEquiv K e.symm).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [renameRingEquiv]
  · intro i
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe,
        renameRingEquiv_X]
    apply (renameRingEquiv K e).injective
    rw [(renameRingEquiv K e).apply_symm_apply, renameRingEquiv_X, Equiv.apply_symm_apply]

private lemma zero_shift_transfer_evalDrop {K : Type*} [CommRing K] {m p k : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) [CharP K p] (hp : p.Prime)
    (u : Fin (N 0) → Fin m → K) :
    ∀ (d₀ r : ℕ) (τ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K)
      (_hτ : ∀ i, IsPolyHomog 1 (τ i)) (b : ℤ),
      (∀ J < b, ∀ x : TowerMod (MvPolynomial (Fin (d₀ + r)) K) m (k + 1) N,
        IsTJDeg K p k J x →
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x = 0 →
        ∃ y : TowerMod (MvPolynomial (Fin (d₀ + r)) K) m (k + 1) N,
          IsTJDeg K p k (J - 2 * (p ^ (k + 1) : ℤ)) y ∧
          towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ y = x) →
      ∀ J < b, ∀ x' : TowerMod (MvPolynomial (Fin r) K) m (k + 1) N,
        IsTJDeg K p k J x' →
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
          (fun i => evalDropHom K d₀ r (τ i)) x' = 0 →
        ∃ y' : TowerMod (MvPolynomial (Fin r) K) m (k + 1) N,
          IsTJDeg K p k (J - 2 * (p ^ (k + 1) : ℤ)) y' ∧
          towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
            (fun i => evalDropHom K d₀ r (τ i)) y' = x'
  | 0, r, τ, _hτ, b, hstep, J, hJb, x', hx'J, hx'cyc => by
    let e := renameRingEquiv K (finCongr (zero_add r))
    have hsymm : e.symm.toRingHom = (renameRingEquiv K (finCongr (zero_add r)).symm).toRingHom :=
      renameRingEquiv_symm_toRingHom K (finCongr (zero_add r))
    have hu : (fun i a => e.toRingHom (MvPolynomial.C (u i a))) =
        fun i a => MvPolynomial.C (u i a) := by
      funext i a; simp [e]
    let x := TowerMod.mapTower e.symm.toRingHom x'
    have hxJ : IsTJDeg K p k J x := by
      change IsTJDeg K p k J (TowerMod.mapTower e.symm.toRingHom x')
      rw [hsymm]
      exact renameRingEquiv_isTJDeg (finCongr (zero_add r)).symm hx'J
    have hx_cyc : towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x = 0 := by
      have h1 := mapTower_towerDiff e.symm.toRingHom (p := p) (k := k) hN
        (fun i a => MvPolynomial.C (u i a))
        (fun i => evalDropHom K 0 r (τ i)) x'
      have he_τ : (fun i => e.symm.toRingHom (evalDropHom K 0 r (τ i))) = τ := by
        funext i
        change e.symm (e (τ i)) = τ i
        exact e.symm_apply_apply (τ i)
      have he_u : (fun i a => e.symm.toRingHom (MvPolynomial.C (u i a))) =
          fun i a => MvPolynomial.C (u i a) := by
        funext i a
        change e.symm (MvPolynomial.C (u i a)) = MvPolynomial.C (u i a)
        rw [← e.symm_apply_apply (MvPolynomial.C (u i a)), renameRingEquiv_C]
      rw [he_u, he_τ] at h1
      change towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
        (TowerMod.mapTower e.symm.toRingHom x') = 0
      rw [← h1, hx'cyc, TowerMod.mapTower_zero]
    obtain ⟨y, hyJ, hDy⟩ := hstep J hJb x hxJ hx_cyc
    refine ⟨TowerMod.mapTower e.toRingHom y, renameRingEquiv_isTJDeg (finCongr (zero_add r)) hyJ, ?_⟩
    have h1 := mapTower_towerDiff e.toRingHom (p := p) (k := k) hN
      (fun i a => MvPolynomial.C (u i a)) τ y
    have he_τ : (fun i => e.toRingHom (τ i)) = fun i => evalDropHom K 0 r (τ i) := rfl
    rw [hu, he_τ] at h1
    rw [← h1, hDy]
    funext q
    exact e.apply_symm_apply (x' q)
  | d₀ + 1, r, τ, hτ, b, hstep, J, hJb, x', hx'J, hx'cyc => by
    let e := renameRingEquiv K (finCongr (Nat.succ_add d₀ r))
    have hsymm : e.symm.toRingHom =
        (renameRingEquiv K (finCongr (Nat.succ_add d₀ r)).symm).toRingHom :=
      renameRingEquiv_symm_toRingHom K (finCongr (Nat.succ_add d₀ r))
    let τ₁ : Fin (N (Fin.last k)) → MvPolynomial (Fin ((d₀ + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin (N (Fin.last k)) → MvPolynomial (Fin (d₀ + r)) K :=
      fun i => evalZeroHom K (d₀ + r) (τ₁ i)
    have hτ₁ : ∀ i, IsPolyHomog 1 (τ₁ i) := fun i =>
      renameRingEquiv_isPolyHomog (finCongr (Nat.succ_add d₀ r)) (hτ i)
    have hτ₂ : ∀ i, IsPolyHomog 1 (τ₂ i) := fun i => evalZeroHom_isPolyHomog (hτ₁ i)
    have hu : (fun i a => e.toRingHom (MvPolynomial.C (u i a))) =
        fun i a => MvPolynomial.C (u i a) := by
      funext i a; simp [e]
    have hstep₁ : ∀ J' < b, ∀ x : TowerMod (MvPolynomial (Fin ((d₀ + r) + 1)) K) m (k + 1) N,
        IsTJDeg K p k J' x →
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁ x = 0 →
        ∃ y : TowerMod (MvPolynomial (Fin ((d₀ + r) + 1)) K) m (k + 1) N,
          IsTJDeg K p k (J' - 2 * (p ^ (k + 1) : ℤ)) y ∧
          towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₁ y = x := by
      intro J' hJ'b x hxJ' hxcyc'
      let x₀ := TowerMod.mapTower e.symm.toRingHom x
      have hx₀J : IsTJDeg K p k J' x₀ := by
        change IsTJDeg K p k J' (TowerMod.mapTower e.symm.toRingHom x)
        rw [hsymm]
        exact renameRingEquiv_isTJDeg (finCongr (Nat.succ_add d₀ r)).symm hxJ'
      have hx₀cyc : towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ x₀ = 0 := by
        have h1 := mapTower_towerDiff e.symm.toRingHom (p := p) (k := k) hN
          (fun i a => MvPolynomial.C (u i a)) τ₁ x
        have he_τ : (fun i => e.symm.toRingHom (τ₁ i)) = τ := by
          funext i
          change e.symm (e (τ i)) = τ i
          exact e.symm_apply_apply (τ i)
        have he_u : (fun i a => e.symm.toRingHom (MvPolynomial.C (u i a))) =
            fun i a => MvPolynomial.C (u i a) := by
          funext i a
          change e.symm (MvPolynomial.C (u i a)) = MvPolynomial.C (u i a)
          rw [← e.symm_apply_apply (MvPolynomial.C (u i a)), renameRingEquiv_C]
        rw [he_u, he_τ] at h1
        change towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ
          (TowerMod.mapTower e.symm.toRingHom x) = 0
        rw [← h1, hxcyc', TowerMod.mapTower_zero]
      obtain ⟨y₀, hy₀J, hDy₀⟩ := hstep J' hJ'b x₀ hx₀J hx₀cyc
      refine ⟨TowerMod.mapTower e.toRingHom y₀,
        renameRingEquiv_isTJDeg (finCongr (Nat.succ_add d₀ r)) hy₀J, ?_⟩
      have h1 := mapTower_towerDiff e.toRingHom (p := p) (k := k) hN
        (fun i a => MvPolynomial.C (u i a)) τ y₀
      have he_τ : (fun i => e.toRingHom (τ i)) = τ₁ := rfl
      rw [hu, he_τ] at h1
      rw [← h1, hDy₀]
      funext q
      exact e.apply_symm_apply (x q)
    have hstep₂ := zero_shift_transfer_evalZeroStep hp hN u τ₁ hτ₁ b hstep₁
    exact zero_shift_transfer_evalDrop hN hp u d₀ r τ₂ hτ₂ b hstep₂ J hJb x' hx'J hx'cyc

/-- Lemma `lem:transfer`(b): Zero-shift bigrading transfer from `C^{(k+1)}` to `C_0^{(k+1)}`. -/
theorem zero_shift_transfer_b {K : Type*} [Field K] {m p k : ℕ} [CharP K p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → K) (b : ℤ)
    (hvan : ∀ h : ℤ, h < b →
      TCohomVanishes p k
        (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) MvPolynomial.X) h)
    {J : ℤ} (hJb : J < b)
    {x : TowerMod K m (k + 1) N}
    (hxJ : IsJPrevWeight p k J x)
    (hxcyc : towerDiff p k hN u 0 x = 0) :
    ∃ y : TowerMod K m (k + 1) N,
      IsJPrevWeight p k (J - 2 * (p ^ (k + 1) : ℤ)) y ∧
      towerDiff p k hN u 0 y = x := by
  let _ : CharP (MvPolynomial (Fin (N (Fin.last k))) K) p := mvPoly_charP
  let d₀ := N (Fin.last k)
  let e_cong := renameRingEquiv K (finCongr (Nat.add_zero d₀).symm)
  let τ₀ : Fin d₀ → MvPolynomial (Fin (d₀ + 0)) K := fun i => e_cong (MvPolynomial.X i)
  have hτ₀ : ∀ i, IsPolyHomog 1 (τ₀ i) := fun i =>
    renameRingEquiv_isPolyHomog (finCongr (Nat.add_zero d₀).symm) (IsPolyHomog.X i)
  have hvan₀ : ∀ h' < b, TCohomVanishes p k
      (towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₀) h' := by
    intro h' hh'
    have h1 := (tCohomVanishes_mapTower_equiv_iff e_cong hN (p := p) (k := k)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := h')).mpr (hvan h' hh')
    have hu : (fun i a => e_cong (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      funext i a; simp [e_cong]
    simpa only [hu] using h1
  have hstep₀ :
      ∀ J' < b, ∀ x' : TowerMod (MvPolynomial (Fin (d₀ + 0)) K) m (k + 1) N,
        IsTJDeg K p k J' x' →
        towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₀ x' = 0 →
        ∃ y : TowerMod (MvPolynomial (Fin (d₀ + 0)) K) m (k + 1) N,
          IsTJDeg K p k (J' - 2 * (p ^ (k + 1) : ℤ)) y ∧
          towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) τ₀ y = x' :=
    fun _ hJ'b _ hxJ' hxcyc' =>
      zero_shift_transfer_a hN u τ₀ hτ₀ b hvan₀ hJ'b hxJ' hxcyc'
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  let x' := TowerMod.mapTower e0.symm.toRingHom x
  have hx'J : IsTJDeg K p k J x' := by
    intro S I e hne
    have he0 : e = 0 := Finsupp.ext fun i => i.elim0
    subst he0
    rw [Finsupp.sum_zero_index, mul_zero, add_zero]
    have hSI : x (S, I) ≠ 0 := by
      intro h0
      apply hne
      simp [x', h0]
    by_contra hneJ
    exact hSI (hxJ S I hneJ)
  have hτ_zero : (fun i => evalDropHom K d₀ 0 (τ₀ i)) =
      fun _ => (0 : MvPolynomial (Fin 0) K) := by
    funext i
    dsimp only [τ₀]
    rw [renameRingEquiv_X]
    exact evalDropHom_X_lt K d₀ 0 (finCongr (Nat.add_zero d₀).symm i) (by simp)
  have hx'cyc : towerDiff p k hN (fun i a => MvPolynomial.C (u i a))
      (fun i => evalDropHom K d₀ 0 (τ₀ i)) x' = 0 := by
    rw [hτ_zero]
    have h1 := mapTower_towerDiff e0.symm.toRingHom (p := p) (k := k) hN u 0 x
    have he_u : (fun i a => e0.symm.toRingHom (u i a)) = fun i a => MvPolynomial.C (u i a) := by
      funext i a
      change (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm (u i a) = MvPolynomial.C (u i a)
      simp
    have he_τ : (fun (i : Fin d₀) => e0.symm.toRingHom ((0 : Fin d₀ → K) i)) = fun _ => 0 := by
      funext i; simp
    change towerDiff p k hN (fun i a => MvPolynomial.C (u i a)) (fun _ => 0)
      (TowerMod.mapTower e0.symm.toRingHom x) = 0
    rw [← he_u, ← he_τ, ← h1, hxcyc, TowerMod.mapTower_zero]
  obtain ⟨y', hy'J, hDy'⟩ :=
    zero_shift_transfer_evalDrop hN hp u d₀ 0 τ₀ hτ₀ b hstep₀ J hJb x' hx'J hx'cyc
  refine ⟨TowerMod.mapTower e0.toRingHom y', ?_, ?_⟩
  · intro S I hne
    change e0 (y' (S, I)) = 0
    have hy0 : y' (S, I) = 0 := by
      ext e
      have he0 : e = 0 := Finsupp.ext fun i => i.elim0
      subst he0
      by_contra hne'
      have hJ := hy'J S I 0 hne'
      rw [Finsupp.sum_zero_index, mul_zero, add_zero] at hJ
      exact hne hJ
    rw [hy0, map_zero]
  · rw [hτ_zero] at hDy'
    have h1 := mapTower_towerDiff e0.toRingHom (p := p) (k := k) hN
      (fun i a => MvPolynomial.C (u i a)) (fun _ => (0 : MvPolynomial (Fin 0) K)) y'
    have he_u : (fun i a => e0.toRingHom (MvPolynomial.C (u i a))) = u := by
      ext i a; simp [e0]
    have he_τ : (fun (i : Fin d₀) => e0.toRingHom (0 : MvPolynomial (Fin 0) K)) = 0 := by
      ext i; simp
    rw [he_u, he_τ] at h1
    rw [← h1, hDy']
    ext q
    simp [x']

/-! #### Layer-splitting helpers for `zero_shift_transfer_c` and `top_layer_cocycle_not_boundary` -/

private def castLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc)) : LayerIdx (k + 2) N_next :=
  ⟨e.1.castSucc, e.2⟩

private def topLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (i : Fin (N_next (Fin.last (k + 1)))) : LayerIdx (k + 2) N_next :=
  ⟨Fin.last (k + 1), i⟩

private lemma castLayer_injective {k : ℕ} {N_next : Fin (k + 2) → ℕ} :
    Function.Injective (castLayer (k := k) (N_next := N_next)) := by
  rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ h
  have hr : r₁.castSucc = r₂.castSucc := congrArg Sigma.fst h
  have hr' : r₁ = r₂ := Fin.castSucc_injective (k + 1) hr
  subst hr'
  have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp h).2
  subst hi
  rfl

private lemma topLayer_injective {k : ℕ} {N_next : Fin (k + 2) → ℕ} :
    Function.Injective (topLayer (k := k) (N_next := N_next)) := by
  intro i₁ i₂ h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

private lemma castLayer_lt_topLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc))
    (i : Fin (N_next (Fin.last (k + 1)))) :
    castLayer e < topLayer i := by
  rw [layerIdx_lt_iff]
  left
  exact Fin.castSucc_lt_last e.1

private lemma castLayer_lt_castLayer_iff {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (e₁ e₂ : LayerIdx (k + 1) (fun r => N_next r.castSucc)) :
    castLayer e₁ < castLayer e₂ ↔ e₁ < e₂ := by
  simp only [layerIdx_lt_iff, castLayer]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]

private lemma castLayer_ne_topLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc))
    (i : Fin (N_next (Fin.last (k + 1)))) :
    castLayer e ≠ topLayer i :=
  ne_of_lt (castLayer_lt_topLayer e i)

private def topFilter {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I : Finset (LayerIdx (k + 2) N_next)) : Finset (Fin (N_next (Fin.last (k + 1)))) :=
  Finset.univ.filter fun i => topLayer i ∈ I

private def lowFilter {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I : Finset (LayerIdx (k + 2) N_next)) :
    Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)) :=
  Finset.univ.filter fun e => castLayer e ∈ I

private def combineLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    Finset (LayerIdx (k + 2) N_next) :=
  I_prev.image castLayer ∪ I_last.image topLayer

private lemma mem_combineLayer_castLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1)))))
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc)) :
    castLayer e ∈ combineLayer I_prev I_last ↔ e ∈ I_prev := by
  simp only [combineLayer, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e', he', heq⟩ | ⟨i, _, heq⟩)
    · rwa [← castLayer_injective heq]
    · exact absurd heq.symm (castLayer_ne_topLayer e i)
  · intro he
    exact Or.inl ⟨e, he, rfl⟩

private lemma mem_combineLayer_topLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1)))))
    (i : Fin (N_next (Fin.last (k + 1)))) :
    topLayer i ∈ combineLayer I_prev I_last ↔ i ∈ I_last := by
  simp only [combineLayer, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, _, heq⟩ | ⟨i', hi', heq⟩)
    · exact absurd heq (castLayer_ne_topLayer e i)
    · rwa [← topLayer_injective heq]
  · intro hi
    exact Or.inr ⟨i, hi, rfl⟩

private lemma combineLayer_lowFilter_topFilter {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I : Finset (LayerIdx (k + 2) N_next)) :
    combineLayer (lowFilter I) (topFilter I) = I := by
  ext e
  simp only [combineLayer, lowFilter, topFilter, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨e', he', rfl⟩ | ⟨i, hi, rfl⟩) <;> assumption
  · intro he
    rcases e with ⟨r, j⟩
    induction r using Fin.lastCases with
    | last =>
      right
      exact ⟨j, he, rfl⟩
    | cast r' =>
      left
      exact ⟨⟨r', j⟩, he, rfl⟩

private lemma topFilter_combineLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    topFilter (combineLayer I_prev I_last) = I_last := by
  ext i
  simp [topFilter, mem_combineLayer_topLayer]

private lemma lowFilter_combineLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    lowFilter (combineLayer I_prev I_last) = I_prev := by
  ext e
  simp [lowFilter, mem_combineLayer_castLayer]

private lemma combineLayer_erase_castLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1)))))
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc)) :
    (combineLayer I_prev I_last).erase (castLayer e) = combineLayer (I_prev.erase e) I_last := by
  ext e'
  rcases e' with ⟨r, j⟩
  induction r using Fin.lastCases with
  | last =>
    have hne : topLayer j ≠ castLayer e := (castLayer_ne_topLayer e j).symm
    change topLayer j ∈ (combineLayer I_prev I_last).erase (castLayer e) ↔
      topLayer j ∈ combineLayer (I_prev.erase e) I_last
    rw [Finset.mem_erase, mem_combineLayer_topLayer, mem_combineLayer_topLayer]
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  | cast r' =>
    let e'' : LayerIdx (k + 1) (fun r => N_next r.castSucc) := ⟨r', j⟩
    change castLayer e'' ∈ (combineLayer I_prev I_last).erase (castLayer e) ↔
      castLayer e'' ∈ combineLayer (I_prev.erase e) I_last
    rw [Finset.mem_erase, mem_combineLayer_castLayer, mem_combineLayer_castLayer,
        Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (congrArg castLayer h), h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun h => h1 (castLayer_injective h), h2⟩⟩

private lemma extSign_castLayer_combineLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc))
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    TowerMod.extSign (castLayer e) (combineLayer I_prev I_last) = TowerMod.extSign e I_prev := by
  unfold TowerMod.extSign
  have hfilt :
      (combineLayer I_prev I_last).filter (· < castLayer e) =
        (I_prev.filter (· < e)).image castLayer := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx_mem, hx_lt⟩
      rcases x with ⟨r, j⟩
      induction r using Fin.lastCases with
      | last =>
        exfalso
        exact lt_asymm (castLayer_lt_topLayer e j) hx_lt
      | cast r' =>
        refine ⟨⟨r', j⟩, ⟨(mem_combineLayer_castLayer I_prev I_last ⟨r', j⟩).mp hx_mem,
          (castLayer_lt_castLayer_iff ⟨r', j⟩ e).mp hx_lt⟩, rfl⟩
    · rintro ⟨e', ⟨he'_mem, he'_lt⟩, rfl⟩
      exact ⟨(mem_combineLayer_castLayer I_prev I_last e').mpr he'_mem,
        (castLayer_lt_castLayer_iff e' e).mpr he'_lt⟩
  rw [hfilt, Finset.card_image_of_injective _ castLayer_injective]

private lemma topFilter_erase_topLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I : Finset (LayerIdx (k + 2) N_next)) (i : Fin (N_next (Fin.last (k + 1)))) :
    topFilter (I.erase (topLayer i)) = (topFilter I).erase i := by
  ext j
  simp only [topFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (congrArg topLayer h), h2⟩,
         fun ⟨h1, h2⟩ => ⟨fun h => h1 (topLayer_injective h), h2⟩⟩

private lemma topFilter_erase_castLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I : Finset (LayerIdx (k + 2) N_next))
    (e : LayerIdx (k + 1) (fun r => N_next r.castSucc)) :
    topFilter (I.erase (castLayer e)) = topFilter I := by
  ext j
  simp only [topFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨(castLayer_ne_topLayer e j).symm, h⟩⟩

private lemma jTowerWeight_combineLayer {p k m : ℕ} {N_next : Fin (k + 2) → ℕ}
    (S : Finset (Fin m))
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    jTowerWeight p (k + 1) S (combineLayer I_prev I_last) = jPrevWeight p k S I_prev := by
  unfold jTowerWeight jPrevWeight towerWeight
  have hdisj : Disjoint (I_prev.image castLayer) (I_last.image topLayer) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i, _, heq⟩
    exact castLayer_ne_topLayer e i heq.symm
  rw [combineLayer, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => castLayer_injective h),
      Finset.sum_image (fun a _ b _ h => topLayer_injective h)]
  have htop0 : ∑ i ∈ I_last,
      (2 * (p ^ (k + 1) : ℤ) - 2 * (p ^ ((topLayer (N_next := N_next) i).1 : ℕ) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [topLayer]
  have hprev :
      ∑ e ∈ I_prev,
        (2 * (p ^ (k + 1) : ℤ) - 2 * (p ^ ((castLayer (N_next := N_next) e).1 : ℕ) : ℤ)) =
      (∑ e ∈ I_prev, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))) +
        (p ^ (k + 1) : ℤ) * (I_prev.card : ℤ) := by
    have hconst : (p ^ (k + 1) : ℤ) * (I_prev.card : ℤ) = ∑ _e ∈ I_prev, (p ^ (k + 1) : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [castLayer, Fin.val_castSucc]
    ring
  rw [htop0, add_zero, hprev]
  ring

private lemma card_combineLayer {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_prev : Finset (LayerIdx (k + 1) (fun r => N_next r.castSucc)))
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    (combineLayer I_prev I_last).card = I_prev.card + I_last.card := by
  have hdisj : Disjoint (I_prev.image castLayer) (I_last.image topLayer) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i, _, heq⟩
    exact castLayer_ne_topLayer e i heq.symm
  rw [combineLayer, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective I_prev castLayer_injective,
      Finset.card_image_of_injective I_last topLayer_injective]

private lemma topFilter_card_le {k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I : Finset (LayerIdx (k + 2) N_next)) :
    (topFilter I).card ≤ I.card := by
  have hsub : (topFilter I).image topLayer ⊆ I := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  calc (topFilter I).card = ((topFilter I).image topLayer).card :=
        (Finset.card_image_of_injective (topFilter I) topLayer_injective).symm
    _ ≤ I.card := Finset.card_le_card hsub

private def sliceOf {R : Type*} {m k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (x : TowerMod R m (k + 2) N_next)
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    TowerMod R m (k + 1) (fun r => N_next r.castSucc) :=
  fun q => x (q.1, combineLayer q.2 I_last)

private def embedSlice {R : Type*} [Zero R] {m k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (I_last : Finset (Fin (N_next (Fin.last (k + 1)))))
    (y : TowerMod R m (k + 1) (fun r => N_next r.castSucc)) :
    TowerMod R m (k + 2) N_next :=
  fun q => if topFilter q.2 = I_last then y (q.1, lowFilter q.2) else 0

private def towerDiffLow {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ} {N_next : Fin (k + 2) → ℕ}
    (hN_next : Antitone N_next) (u : Fin (N_next 0) → Fin m → R) :
    TowerMod R m (k + 2) N_next →ₗ[R] TowerMod R m (k + 2) N_next :=
  ∑ e : LayerIdx (k + 1) (fun r => N_next r.castSucc),
    TowerMod.mulALin
      (divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN_next (Fin.zero_le e.1.castSucc))⟩)
        (p ^ (e.1 : ℕ))) ∘ₗ TowerMod.eps (castLayer e)

private def towerDiffTop {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ} {N_next : Fin (k + 2) → ℕ}
    (hN_next : Antitone N_next) (u : Fin (N_next 0) → Fin m → R) :
    TowerMod R m (k + 2) N_next →ₗ[R] TowerMod R m (k + 2) N_next :=
  ∑ i : Fin (N_next (Fin.last (k + 1))),
    TowerMod.mulALin
      (divPow (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN_next (Fin.zero_le (Fin.last (k + 1))))⟩)
        (p ^ (k + 1))) ∘ₗ TowerMod.eps (topLayer i)

/-- Restrict `u : Fin (N_next 0) → Fin m → R` to `Fin (N_next (Fin.castSucc 0)) → Fin m → R`. -/
abbrev restrictFirst {R : Type*} {m k : ℕ} {N_next : Fin (k + 2) → ℕ}
    (u : Fin (N_next 0) → Fin m → R) :
    Fin (N_next (Fin.castSucc (0 : Fin (k + 1)))) → Fin m → R :=
  fun i => u ⟨i.1, by simpa [Fin.castSucc_zero] using i.2⟩

private lemma towerDiff_zero_eq_low_add_top {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ}
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next) (u : Fin (N_next 0) → Fin m → R)
    (x : TowerMod R m (k + 2) N_next) :
    towerDiff p (k + 1) hN_next u 0 x = towerDiffLow p k hN_next u x + towerDiffTop p k hN_next u x := by
  rw [towerDiff_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  let f : LayerIdx (k + 2) N_next → TowerMod R m (k + 2) N_next := fun e =>
    TowerMod.mulA
      (divPow (u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN_next (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
      (TowerMod.eps e x)
  change ∑ e : LayerIdx (k + 2) N_next, f e = _
  rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]
  congr 1
  · rw [towerDiffLow, LinearMap.sum_apply, Fintype.sum_sigma]
    rfl
  · rw [towerDiffTop, LinearMap.sum_apply]
    rfl

private lemma sliceOf_towerDiffLow {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ}
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next) (u : Fin (N_next 0) → Fin m → R)
    (x : TowerMod R m (k + 2) N_next)
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    let hN_prev : Antitone (fun r : Fin (k + 1) => N_next r.castSucc) :=
      fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h)
    sliceOf (towerDiffLow p k hN_next u x) I_last =
      towerDiff p k hN_prev (restrictFirst u) 0 (sliceOf x I_last) := by
  intro hN_prev
  ext ⟨S, I_prev⟩
  rw [sliceOf, towerDiffLow, LinearMap.sum_apply, Finset.sum_apply, towerDiff_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.mulA_apply,
    restrictFirst]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  rw [TowerMod.eps_apply, TowerMod.eps_apply]
  by_cases he : e ∈ I_prev
  · have he' : castLayer e ∈ combineLayer I_prev I_last :=
      (mem_combineLayer_castLayer I_prev I_last e).mpr he
    rw [ite_eq_left he', ite_eq_left he, extSign_castLayer_combineLayer,
        combineLayer_erase_castLayer]
    rfl
  · have he' : castLayer e ∉ combineLayer I_prev I_last :=
      fun h => he ((mem_combineLayer_castLayer I_prev I_last e).mp h)
    rw [ite_eq_right he', ite_eq_right he]

private lemma towerDiffLow_embedSlice {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ}
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next) (u : Fin (N_next 0) → Fin m → R)
    (I_last : Finset (Fin (N_next (Fin.last (k + 1)))))
    (y : TowerMod R m (k + 1) (fun r => N_next r.castSucc)) :
    let hN_prev : Antitone (fun r : Fin (k + 1) => N_next r.castSucc) :=
      fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h)
    towerDiffLow p k hN_next u (embedSlice I_last y) =
      embedSlice I_last (towerDiff p k hN_prev (restrictFirst u) 0 y) := by
  intro hN_prev
  ext ⟨S, I⟩
  rw [towerDiffLow, LinearMap.sum_apply, Finset.sum_apply, embedSlice]
  by_cases hI : topFilter I = I_last
  · rw [ite_eq_left hI, towerDiff_apply]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.mulA_apply,
      restrictFirst]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    have hcomb : I = combineLayer (lowFilter I) I_last := by
      rw [← hI, combineLayer_lowFilter_topFilter]
    rw [TowerMod.eps_apply, TowerMod.eps_apply]
    have hmem : castLayer e ∈ I ↔ e ∈ lowFilter I := by
      conv_lhs => rw [hcomb]
      exact mem_combineLayer_castLayer (lowFilter I) I_last e
    by_cases he : e ∈ lowFilter I
    · rw [ite_eq_left (hmem.mpr he), ite_eq_left he, embedSlice,
          topFilter_erase_castLayer, ite_eq_left hI]
      have hcomb_eq : I = combineLayer (lowFilter I) I_last := hcomb
      have herase : lowFilter (I.erase (castLayer e)) = (lowFilter I).erase e := by
        conv_lhs => rw [hcomb_eq, combineLayer_erase_castLayer, lowFilter_combineLayer]
      have hsign : TowerMod.extSign (castLayer e) I = TowerMod.extSign e (lowFilter I) := by
        conv_lhs => rw [hcomb_eq]
        exact extSign_castLayer_combineLayer e (lowFilter I) I_last
      rw [herase, hsign]
    · rw [ite_eq_right (mt hmem.mp he), ite_eq_right he]
  · rw [ite_eq_right hI]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.mulA_apply]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [TowerMod.eps_apply]
    split_ifs with he
    · rw [embedSlice, topFilter_erase_castLayer, ite_eq_right hI, mul_zero, mul_zero]
    · rw [mul_zero]

private lemma towerDiffTop_eq_zero_of_lt {R : Type*} [CommRing R] (p k : ℕ) {m : ℕ}
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next) (u : Fin (N_next 0) → Fin m → R)
    {q : ℕ} {x : TowerMod R m (k + 2) N_next}
    (hx : ∀ S I, (topFilter I).card < q → x (S, I) = 0)
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 2) N_next)) (hIq : (topFilter I).card ≤ q) :
    towerDiffTop p k hN_next u x (S, I) = 0 := by
  rw [towerDiffTop, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [LinearMap.comp_apply, TowerMod.mulALin_apply, TowerMod.mulA_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [TowerMod.eps_apply]
  split_ifs with hi
  · have hi_filt : i ∈ topFilter I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hcard : (topFilter (I.erase (topLayer i))).card < q := by
      rw [topFilter_erase_topLayer]
      have h1 := Finset.card_erase_add_one hi_filt
      omega
    rw [hx (S \ J) (I.erase (topLayer i)) hcard, mul_zero, mul_zero]
  · rw [mul_zero]

private lemma embedSlice_lt_eq_zero {R : Type*} [Zero R] {m k q : ℕ} {N_next : Fin (k + 2) → ℕ}
    {I_last : Finset (Fin (N_next (Fin.last (k + 1))))} (hI_card : I_last.card = q)
    (y : TowerMod R m (k + 1) (fun r => N_next r.castSucc))
    (S : Finset (Fin m)) (I : Finset (LayerIdx (k + 2) N_next)) (hIq : (topFilter I).card < q) :
    embedSlice I_last y (S, I) = 0 := by
  rw [embedSlice]
  split_ifs with h
  · exfalso; dsimp only at h; subst h; omega
  · rfl

private lemma embedSlice_isJWeight {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ} {m : ℕ}
    {N_next : Fin (k + 2) → ℕ} (I_last : Finset (Fin (N_next (Fin.last (k + 1)))))
    {y : TowerMod R m (k + 1) (fun r => N_next r.castSucc)}
    (hy : IsJPrevWeight p k J y) :
    IsJWeight p (k + 1) J (embedSlice I_last y) := by
  intro S I hne
  rw [embedSlice]
  split_ifs with hI
  · apply hy
    have hcomb : I = combineLayer (lowFilter I) I_last := by
      rw [← hI, combineLayer_lowFilter_topFilter]
    have hwt : jTowerWeight p (k + 1) S I = jPrevWeight p k S (lowFilter I) := by
      conv_lhs => rw [hcomb]
      exact jTowerWeight_combineLayer S (lowFilter I) I_last
    rwa [← hwt]
  · rfl

private lemma sliceOf_isJPrevWeight {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ} {m : ℕ}
    {N_next : Fin (k + 2) → ℕ} {x : TowerMod R m (k + 2) N_next}
    (hx : IsJWeight p (k + 1) J x)
    (I_last : Finset (Fin (N_next (Fin.last (k + 1))))) :
    IsJPrevWeight p k J (sliceOf x I_last) := by
  intro S I_prev hne
  rw [sliceOf]
  apply hx
  rwa [jTowerWeight_combineLayer]

private lemma zero_shift_clear_top_lt {K : Type*} [Field K] {m p k : ℕ} [CharP K p] (hp : p.Prime)
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next)
    (u : Fin (N_next 0) → Fin m → K) (b : ℤ)
    (hvan : ∀ h : ℤ, h < b →
      TCohomVanishes p k
        (towerDiff p k (fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h))
          (fun i a => MvPolynomial.C (restrictFirst u i a)) MvPolynomial.X) h) :
    ∀ (q₀ : ℕ) {J : ℤ} (_hJb : J < b) {z : TowerMod K m (k + 2) N_next}
      (_hzJ : IsJWeight p (k + 1) J z)
      (_hDz : ∀ S I, (topFilter I).card < q₀ → towerDiff p (k + 1) hN_next u 0 z (S, I) = 0),
      ∃ w : TowerMod K m (k + 2) N_next,
        IsJWeight p (k + 1) (J - 2 * (p ^ (k + 1) : ℤ)) w ∧
        ∀ S I, (topFilter I).card < q₀ →
          (z - towerDiff p (k + 1) hN_next u 0 w) (S, I) = 0
  | 0, J, _hJb, z, _hzJ, _hDz => by
    refine ⟨0, IsJWeight.zero p (k + 1) _, fun S I hlt => ?_⟩
    exfalso; omega
  | q + 1, J, hJb, z, hzJ, hDz => by
    let N_prev : Fin (k + 1) → ℕ := fun r => N_next r.castSucc
    let hN_prev : Antitone N_prev := fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h)
    have hDz_q : ∀ S I, (topFilter I).card < q → towerDiff p (k + 1) hN_next u 0 z (S, I) = 0 :=
      fun S I hlt => hDz S I (by omega)
    obtain ⟨w₀, hw₀J, hw₀_clear⟩ :=
      zero_shift_clear_top_lt hp hN_next u b hvan q hJb hzJ hDz_q
    let z₁ : TowerMod K m (k + 2) N_next := z - towerDiff p (k + 1) hN_next u 0 w₀
    have hz₁J : IsJWeight p (k + 1) J z₁ := by
      refine hzJ.sub ?_
      have h1 := towerDiff_zero_isJWeight hN_next u hw₀J
      have heq : J - 2 * (p ^ (k + 1) : ℤ) + 2 * (p ^ (k + 1) : ℤ) = J := by ring
      rwa [heq] at h1
    have hz₁_lt : ∀ S I, (topFilter I).card < q → z₁ (S, I) = 0 := hw₀_clear
    have hDz₁_q : ∀ S I, (topFilter I).card < q + 1 →
        towerDiff p (k + 1) hN_next u 0 z₁ (S, I) = 0 := by
      intro S I hlt
      simp only [z₁, map_sub, Pi.sub_apply, towerDiff_sq hp hN_next u 0 w₀, Pi.zero_apply, sub_zero]
      exact hDz S I hlt
    have hslice_cyc : ∀ I_last : Finset (Fin (N_next (Fin.last (k + 1)))),
        I_last.card = q →
        ∃ y_sl : TowerMod K m (k + 1) N_prev,
          IsJPrevWeight p k (J - 2 * (p ^ (k + 1) : ℤ)) y_sl ∧
          towerDiff p k hN_prev (restrictFirst u) 0 y_sl = sliceOf z₁ I_last := by
      intro I_last hI_card
      have hcyc : towerDiff p k hN_prev (restrictFirst u) 0 (sliceOf z₁ I_last) = 0 := by
        rw [← sliceOf_towerDiffLow p k hN_next u z₁ I_last]
        ext ⟨S, I_prev⟩
        rw [sliceOf]
        have htop_card : (topFilter (combineLayer I_prev I_last)).card = q := by
          rw [topFilter_combineLayer, hI_card]
        have h0 := hDz₁_q S (combineLayer I_prev I_last) (by omega)
        rw [towerDiff_zero_eq_low_add_top, Pi.add_apply,
            towerDiffTop_eq_zero_of_lt p k hN_next u hz₁_lt S (combineLayer I_prev I_last)
              (by omega),
            add_zero] at h0
        exact h0
      exact zero_shift_transfer_b hp hN_prev (restrictFirst u) b hvan hJb
        (sliceOf_isJPrevWeight hz₁J I_last) hcyc
    let topCardSet :=
      (Finset.univ : Finset (Finset (Fin (N_next (Fin.last (k + 1)))))).filter (fun s => s.card = q)
    choose y_sl hy_slJ hy_slD using fun I_last (h : I_last ∈ topCardSet) =>
      hslice_cyc I_last (Finset.mem_filter.mp h).2
    let w_q : TowerMod K m (k + 2) N_next :=
      ∑ I_last ∈ topCardSet.attach, embedSlice I_last.1 (y_sl I_last.1 I_last.2)
    have hw_qJ : IsJWeight p (k + 1) (J - 2 * (p ^ (k + 1) : ℤ)) w_q := by
      refine IsJWeight.sum topCardSet.attach _ fun I_last _ => ?_
      exact embedSlice_isJWeight I_last.1 (hy_slJ I_last.1 I_last.2)
    have hw_q_lt : ∀ S I, (topFilter I).card < q → w_q (S, I) = 0 := by
      intro S I hlt
      dsimp only [w_q]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun I_last _ => ?_
      exact embedSlice_lt_eq_zero (Finset.mem_filter.mp I_last.2).2 _ S I hlt
    refine ⟨w₀ + w_q, hw₀J.add hw_qJ, fun S I hlt => ?_⟩
    have hsub : z - towerDiff p (k + 1) hN_next u 0 (w₀ + w_q) =
        z₁ - towerDiff p (k + 1) hN_next u 0 w_q := by
      rw [map_add, sub_add_eq_sub_sub]
    rw [hsub, Pi.sub_apply]
    by_cases hlt_q : (topFilter I).card < q
    · have hw_q_top0 : towerDiffTop p k hN_next u w_q (S, I) = 0 :=
        towerDiffTop_eq_zero_of_lt p k hN_next u hw_q_lt S I (by omega)
      have hw_q_low0 : towerDiffLow p k hN_next u w_q (S, I) = 0 := by
        change towerDiffLow p k hN_next u
          (∑ I_last ∈ topCardSet.attach, embedSlice I_last.1 (y_sl I_last.1 I_last.2)) (S, I) = 0
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun I_last _ => ?_
        rw [towerDiffLow_embedSlice]
        exact embedSlice_lt_eq_zero (Finset.mem_filter.mp I_last.2).2 _ S I hlt_q
      rw [hz₁_lt S I hlt_q, towerDiff_zero_eq_low_add_top, Pi.add_apply, hw_q_low0, hw_q_top0,
          add_zero, sub_zero]
    · have hcard_eq : (topFilter I).card = q := by omega
      have hw_q_top0 : towerDiffTop p k hN_next u w_q (S, I) = 0 :=
        towerDiffTop_eq_zero_of_lt p k hN_next u hw_q_lt S I (by omega)
      have hmem : topFilter I ∈ topCardSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_eq⟩
      have hw_q_low : towerDiffLow p k hN_next u w_q (S, I) = z₁ (S, I) := by
        have hsum_low : towerDiffLow p k hN_next u w_q =
            ∑ I_last ∈ topCardSet.attach,
              embedSlice I_last.1
                (towerDiff p k hN_prev (restrictFirst u) 0 (y_sl I_last.1 I_last.2)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun I_last _ => towerDiffLow_embedSlice p k hN_next u _ _
        rw [hsum_low, Finset.sum_apply, Finset.sum_eq_single ⟨topFilter I, hmem⟩]
        · rw [embedSlice, ite_eq_left rfl, hy_slD (topFilter I) hmem, sliceOf,
              combineLayer_lowFilter_topFilter]
        · intro I_last _ hne
          rw [embedSlice]
          split_ifs with heq
          · exfalso; apply hne; exact Subtype.ext heq.symm
          · rfl
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      rw [towerDiff_zero_eq_low_add_top, Pi.add_apply, hw_q_low, hw_q_top0, add_zero, sub_self]

/-- Lemma `lem:transfer`(c): Every `D_0^{(k+2)}`-cocycle homogeneous of `jTowerWeight p (k + 1)`
    degree `J < b` is a `D_0^{(k+2)}`-boundary of `jTowerWeight` degree `J - 2 * p^{k+1}`. -/
theorem zero_shift_transfer_c {K : Type*} [Field K] {m p k : ℕ} [CharP K p] (hp : p.Prime)
    {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next)
    (u : Fin (N_next 0) → Fin m → K) (b : ℤ)
    (hvan : ∀ h : ℤ, h < b →
      TCohomVanishes p k
        (towerDiff p k (fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h))
          (fun i a => MvPolynomial.C (restrictFirst u i a)) MvPolynomial.X) h)
    {J : ℤ} (hJb : J < b)
    {z : TowerMod K m (k + 2) N_next}
    (hzJ : IsJWeight p (k + 1) J z)
    (hzcyc : towerDiff p (k + 1) hN_next u 0 z = 0) :
    ∃ w : TowerMod K m (k + 2) N_next,
      IsJWeight p (k + 1) (J - 2 * (p ^ (k + 1) : ℤ)) w ∧
      towerDiff p (k + 1) hN_next u 0 w = z := by
  let q₀ := N_next (Fin.last (k + 1)) + 1
  obtain ⟨w, hwJ, hclear⟩ := zero_shift_clear_top_lt hp hN_next u b hvan q₀ hJb hzJ
    (fun S I _ => by rw [hzcyc]; rfl)
  refine ⟨w, hwJ, ?_⟩
  symm
  rw [← sub_eq_zero]
  ext ⟨S, I⟩
  apply hclear S I
  have hle : (topFilter I).card ≤ N_next (Fin.last (k + 1)) :=
    (Finset.card_le_univ (topFilter I)).trans (by simp)
  omega

private def extCardProj {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    (c : ℕ) (x : TowerMod R m (k + 1) N) : TowerMod R m (k + 1) N :=
  fun q => if q.2.card = c then x q else 0

private lemma extCardProj_isJWeight {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ} {m : ℕ}
    {N : Fin (k + 1) → ℕ} (c : ℕ) {x : TowerMod R m (k + 1) N} (hx : IsJWeight p k J x) :
    IsJWeight p k J (extCardProj c x) := by
  intro S I hne
  rw [extCardProj]
  split_ifs
  · exact hx S I hne
  · rfl

private lemma towerDiff_zero_extCardProj_succ {R : Type*} [CommRing R] {p k m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    (c : ℕ) (x : TowerMod R m (k + 1) N) :
    towerDiff p k hN u 0 (extCardProj c x) = extCardProj (c + 1) (towerDiff p k hN u 0 x) := by
  ext ⟨S, I⟩
  rw [towerDiff_apply, extCardProj, towerDiff_apply]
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
      rw [extCardProj, ite_eq_left hcard]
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
      rw [extCardProj, ite_eq_right hcard, mul_zero, mul_zero]
    · rw [mul_zero]

private lemma towerDiff_zero_card_zero {R : Type*} [CommRing R] {p k m : ℕ}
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

private lemma isJWeight_jWeightProj_eq {R : Type*} [CommRing R] {p k : ℕ} {J : ℤ} {m : ℕ}
    {N : Fin (k + 1) → ℕ} {x : TowerMod R m (k + 1) N} (hx : IsJWeight p k J x) :
    jWeightProj p k J x = x := by
  ext ⟨S, I⟩
  rw [jWeightProj_apply]
  split_ifs with h
  · rfl
  · exact (hx S I h).symm

private lemma jTowerWeight_erase_sdiff {p k m : ℕ} {N : Fin (k + 1) → ℕ}
    {S L : Finset (Fin m)} (hLS : L ⊆ S) {I : Finset (LayerIdx (k + 1) N)}
    (e : LayerIdx (k + 1) N) (he : e ∈ I) (hL : L.card = p ^ (e.1 : ℕ)) :
    jTowerWeight p k (S \ L) (I.erase e) + 2 * (p ^ k : ℤ) = jTowerWeight p k S I := by
  unfold jTowerWeight
  have hS : (S \ L).card + L.card = S.card := Finset.card_sdiff_add_card_eq_card hLS
  have hI :
      ∑ e' ∈ I, (2 * (p ^ k : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ)) =
        (∑ e' ∈ I.erase e, (2 * (p ^ k : ℤ) - 2 * (p ^ (e'.1 : ℕ) : ℤ))) +
          (2 * (p ^ k : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) := by
    rw [← Finset.add_sum_erase I _ he]
    ring
  have hSZ : ((S \ L).card : ℤ) + (p ^ (e.1 : ℕ) : ℤ) = (S.card : ℤ) := by
    exact_mod_cast hL ▸ hS
  rw [hI]
  linarith

private lemma jWeightProj_towerDiff_zero {R : Type*} [CommRing R] {p k m : ℕ}
    {N : Fin (k + 1) → ℕ} (hN : Antitone N) (u : Fin (N 0) → Fin m → R)
    (J' : ℤ) (x : TowerMod R m (k + 1) N) :
    towerDiff p k hN u 0 (jWeightProj p k J' x) =
      jWeightProj p k (J' + 2 * (p ^ k : ℤ)) (towerDiff p k hN u 0 x) := by
  ext ⟨S, I⟩
  rw [jWeightProj_apply, towerDiff_apply, towerDiff_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
  by_cases hJ : jTowerWeight p k S I = J' + 2 * (p ^ k : ℤ)
  · rw [ite_eq_left hJ]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [TowerMod.mulA_apply]
    refine Finset.sum_congr rfl fun L hL => ?_
    let v := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    by_cases hLcard : L.card = p ^ (e.1 : ℕ)
    · rw [TowerMod.eps_apply, TowerMod.eps_apply]
      split_ifs with he
      · have hwt := jTowerWeight_erase_sdiff (Finset.mem_powerset.mp hL) e he hLcard
        have hwt' : jTowerWeight p k (S \ L) (I.erase e) = J' := by linarith
        rw [jWeightProj_apply, ite_eq_left hwt']
      · rfl
    · have hcoeff0 : (divPow v (p ^ (e.1 : ℕ))).coeff L = 0 := by
        simp [divPow_coeff, hLcard]
      change (divPow v (p ^ (e.1 : ℕ))).coeff L * _ = (divPow v (p ^ (e.1 : ℕ))).coeff L * _
      rw [hcoeff0, zero_mul, zero_mul]
  · rw [ite_eq_right hJ]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [TowerMod.mulA_apply]
    refine Finset.sum_eq_zero fun L hL => ?_
    let v := u ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    by_cases hLcard : L.card = p ^ (e.1 : ℕ)
    · rw [TowerMod.eps_apply]
      split_ifs with he
      · have hwt := jTowerWeight_erase_sdiff (Finset.mem_powerset.mp hL) e he hLcard
        have hne : jTowerWeight p k (S \ L) (I.erase e) ≠ J' := fun h => hJ (by linarith)
        rw [jWeightProj_apply, ite_eq_right hne, mul_zero, mul_zero]
      · rw [mul_zero]
    · have hcoeff0 : (divPow v (p ^ (e.1 : ℕ))).coeff L = 0 := by
        simp [divPow_coeff, hLcard]
      change (divPow v (p ^ (e.1 : ℕ))).coeff L * _ = 0
      rw [hcoeff0, zero_mul]

/-- Top-layer non-boundary theorem:
    If `C^{(k+1)}` vanishes below `b` and `z₀` is a nonzero element of `C_0^{(k+2)}` purely supported
    on the top exterior product `a_{k+1} = N_{k+1}` with total exterior degree `N_{k+1}` and
    `jTowerWeight p (k + 1)`-degree `b`, then `z₀` is NOT a `D_0^{(k+2)}`-boundary. -/
theorem top_layer_cocycle_not_boundary {K : Type*} [Field K] {m p k : ℕ} [CharP K p]
    (hp : p.Prime) {N_next : Fin (k + 2) → ℕ} (hN_next : Antitone N_next)
    (u : Fin (N_next 0) → Fin m → K) (b : ℤ)
    (hvan : ∀ h : ℤ, h < b →
      TCohomVanishes p k
        (towerDiff p k (fun _ _ h => hN_next (Fin.castSucc_le_castSucc_iff.mpr h))
          (fun i a => MvPolynomial.C (restrictFirst u i a)) MvPolynomial.X) h)
    {z₀ : TowerMod K m (k + 2) N_next}
    (hz₀_ne : z₀ ≠ 0)
    (hz₀_J : IsJWeight p (k + 1) b z₀)
    (hz₀_top : ∀ S I, z₀ (S, I) ≠ 0 →
      I.card = N_next (Fin.last (k + 1)) ∧
      ∀ i : Fin (N_next (Fin.last (k + 1))), ⟨Fin.last (k + 1), i⟩ ∈ I) :
    ¬ ∃ η : TowerMod K m (k + 2) N_next,
      towerDiff p (k + 1) hN_next u 0 η = z₀ := by
  rintro ⟨η_raw, hDη_raw⟩
  let η : TowerMod K m (k + 2) N_next := jWeightProj p (k + 1) (b - 2 * (p ^ (k + 1) : ℤ)) η_raw
  have hηJ : IsJWeight p (k + 1) (b - 2 * (p ^ (k + 1) : ℤ)) η :=
    isJWeight_jWeightProj p (k + 1) _ η_raw
  have hDη : towerDiff p (k + 1) hN_next u 0 η = z₀ := by
    dsimp only [η]
    rw [jWeightProj_towerDiff_zero hN_next u, sub_add_cancel, hDη_raw,
        isJWeight_jWeightProj_eq hz₀_J]
  by_cases hN0 : N_next (Fin.last (k + 1)) = 0
  · apply hz₀_ne
    ext ⟨S, I⟩
    by_cases hSI : z₀ (S, I) = 0
    · exact hSI
    · have hcard := (hz₀_top S I hSI).1
      rw [hN0] at hcard
      change z₀ (S, I) = 0
      rw [← hDη, towerDiff_zero_card_zero hN_next u η S I hcard]
  · have hNpos : 1 ≤ N_next (Fin.last (k + 1)) := Nat.pos_of_ne_zero hN0
    let m₀ := N_next (Fin.last (k + 1)) - 1
    let η₀ := extCardProj m₀ η
    have hη₀J : IsJWeight p (k + 1) (b - 2 * (p ^ (k + 1) : ℤ)) η₀ :=
      extCardProj_isJWeight m₀ hηJ
    have hDη₀ : towerDiff p (k + 1) hN_next u 0 η₀ = z₀ := by
      change towerDiff p (k + 1) hN_next u 0 (extCardProj m₀ η) = z₀
      rw [towerDiff_zero_extCardProj_succ, hDη]
      ext ⟨S, I⟩
      rw [extCardProj]
      split_ifs with hcard
      · rfl
      · symm
        by_contra hne
        have h1 := (hz₀_top S I hne).1
        dsimp only at hcard
        apply hcard
        omega
    have hDz_lt : ∀ S I, (topFilter I).card < N_next (Fin.last (k + 1)) →
        towerDiff p (k + 1) hN_next u 0 η₀ (S, I) = 0 := by
      intro S I hlt
      rw [hDη₀]
      by_contra hne
      have hall := (hz₀_top S I hne).2
      have htop_univ : topFilter I = Finset.univ := by
        ext i
        simp only [topFilter, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hall i
      rw [htop_univ, Finset.card_univ, Fintype.card_fin] at hlt
      omega
    have hp_pos : 0 < p := hp.pos
    have hJb : b - 2 * (p ^ (k + 1) : ℤ) < b := by
      have hpos : (0 : ℤ) < 2 * (p ^ (k + 1) : ℤ) := by positivity
      linarith
    obtain ⟨w, _, hclear⟩ :=
      zero_shift_clear_top_lt hp hN_next u b hvan (N_next (Fin.last (k + 1))) hJb hη₀J hDz_lt
    let η' : TowerMod K m (k + 2) N_next :=
      extCardProj m₀ (η₀ - towerDiff p (k + 1) hN_next u 0 w)
    have hDη' : towerDiff p (k + 1) hN_next u 0 η' = z₀ := by
      dsimp only [η']
      rw [towerDiff_zero_extCardProj_succ, map_sub, towerDiff_sq hp hN_next u 0 w, sub_zero,
          Nat.sub_add_cancel hNpos]
      ext ⟨S, I⟩
      rw [extCardProj]
      split_ifs with hcard
      · rw [hDη₀]
      · symm
        by_contra hne
        exact hcard (hz₀_top S I hne).1
    have hη'0 : η' = 0 := by
      ext ⟨S, I⟩
      dsimp only [η']
      rw [extCardProj]
      split_ifs with hcard
      · have htop_lt : (topFilter I).card < N_next (Fin.last (k + 1)) := by
          have hle := topFilter_card_le I
          dsimp only at hcard
          omega
        exact hclear S I htop_lt
      · rfl
    apply hz₀_ne
    rw [← hDη', hη'0, map_zero]

end ZeroShiftTransfer

end AdditiveBases.PrimePower

