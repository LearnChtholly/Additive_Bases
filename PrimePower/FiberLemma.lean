module

/-
  PrimePower/FiberLemma.lean
  Formalization of Lemma `lem:fiber` (Nonzero Fiber Reduction) of `Additive_Bases_All_Prime_Powers.tex`
  for all primes `p ≥ 2` (including `p = 2`) and all tower depths `k : ℕ`:
  - Three-bucket partition of `LayerIdx (k + 1) N` (`g₁`, remaining supported vectors `bucket = 1`, outside `bucket = 2`)
  - Bounded nonnegative `ℕ`-filtration `tFilDeg` splitting `D_std = tD0 + tDpos`
  - Explicit 3-factor tensor decomposition `tD0 ≃ C_one ⊗ (C_mid ⊗ C_zero)` in `GradedComp L' (p ^ (k + 1))`
  - Order-reordering sign `reorderSign` and Künneth cohomology vanishing
  - Filtration climbing + conjugation transfer `nonzero_fiber_reduction`.
-/
public import PrimePower.FiberReduction

@[expose] public section

noncomputable section

open scoped BigOperators

namespace AdditiveBases.PrimePower

section FiberLemmaHelpers

variable {L' : Type*} [Field L']

private lemma neg_one_pow_add_mod {R : Type*} [Ring R] (a b : ℕ) :
    ((-1 : R) ^ (a + 2 * b)) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma invCount_insert_mul {α : Type*} [DecidableEq α] [LinearOrder α]
    (bucket : α → Fin 3) {I : Finset α} {e : α} (he : e ∉ I) :
    let inv := fun S : Finset α => ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ bucket q.2 < bucket q.1).card
    ((-1 : ℤ) ^ (I.filter (· < e)).card) * ((-1 : ℤ) ^ inv (insert e I)) * ((-1 : ℤ) ^ inv I) =
      (-1 : ℤ) ^ ((I.filter fun y => bucket y < bucket e).card +
        (I.filter fun x => bucket x = bucket e ∧ x < e).card) := by
  intro inv
  let A := (I ×ˢ I).filter fun q => q.1 < q.2 ∧ bucket q.2 < bucket q.1
  let B := I.filter fun y => e < y ∧ bucket y < bucket e
  let C := I.filter fun x => x < e ∧ bucket e < bucket x
  have hS : ((insert e I ×ˢ insert e I).filter fun q => q.1 < q.2 ∧ bucket q.2 < bucket q.1) =
      A ∪ (B.image (fun y => (e, y)) ∪ C.image (fun x => (x, e))) := by
    ext ⟨u, v⟩
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨rfl | hu, rfl | hv⟩, hlt, hbuck⟩
      · exact absurd hlt (lt_irrefl _)
      · exact Or.inr (Or.inl ⟨v, ⟨hv, hlt, hbuck⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, ⟨hu, hlt, hbuck⟩, rfl⟩)
      · exact Or.inl ⟨⟨hu, hv⟩, hlt, hbuck⟩
    · rintro (⟨⟨hu, hv⟩, hlt, hbuck⟩ | (⟨y, ⟨hy, hlt, hbuck⟩, heq⟩ | ⟨x, ⟨hx, hlt, hbuck⟩, heq⟩))
      · exact ⟨⟨Or.inr hu, Or.inr hv⟩, hlt, hbuck⟩
      · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨⟨Or.inl rfl, Or.inr hy⟩, hlt, hbuck⟩
      · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨⟨Or.inr hx, Or.inl rfl⟩, hlt, hbuck⟩
  have hdisj_BC : Disjoint (B.image fun y => (e, y)) (C.image fun x => (x, e)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨x, _, heq⟩
    rcases Prod.ext_iff.mp heq with ⟨_, rfl⟩
    exact he (Finset.mem_filter.mp hy).1
  have hdisj_A : Disjoint A (B.image (fun y => (e, y)) ∪ C.image (fun x => (x, e))) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hA hBC
    have hu := (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).1
    have hv := (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).2
    rcases Finset.mem_union.mp hBC with hB | hC
    · rcases Finset.mem_image.mp hB with ⟨y, _, heq⟩
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact he hu
    · rcases Finset.mem_image.mp hC with ⟨x, _, heq⟩
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact he hv
  have hinv_insert : inv (insert e I) = inv I + B.card + C.card := by
    dsimp only [inv]
    rw [hS, Finset.card_union_of_disjoint hdisj_A, Finset.card_union_of_disjoint hdisj_BC,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).1), add_assoc]
  let P₁ := I.filter fun x => x < e ∧ bucket x < bucket e
  let P₂ := I.filter fun x => x < e ∧ bucket x = bucket e
  have hlt_part : I.filter (· < e) = P₁ ∪ P₂ ∪ C := by
    ext x
    simp only [P₁, P₂, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases lt_trichotomy (bucket x) (bucket e) with h | h | h
      · exact Or.inl (Or.inl ⟨hx, hlt, h⟩)
      · exact Or.inl (Or.inr ⟨hx, hlt, h⟩)
      · exact Or.inr ⟨hx, hlt, h⟩
    · rintro ((⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩) | ⟨hx, hlt, _⟩) <;> exact ⟨hx, hlt⟩
  have hP12_disj : Disjoint P₁ P₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1.2 h2.2
  have hP12C_disj : Disjoint (P₁ ∪ P₂) C := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1.2 h2.2,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact lt_irrefl _ h2.2⟩
  have hlt_card : (I.filter (· < e)).card = P₁.card + P₂.card + C.card := by
    rw [hlt_part, Finset.card_union_of_disjoint hP12C_disj, Finset.card_union_of_disjoint hP12_disj]
  have hbelow : P₁ ∪ B = I.filter fun y => bucket y < bucket e := by
    ext y
    simp only [P₁, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _, hb⟩ | ⟨hy, _, hb⟩) <;> exact ⟨hy, hb⟩
    · rintro ⟨hy, hb⟩
      have hne_y : y ≠ e := fun h => he (h ▸ hy)
      rcases lt_or_gt_of_ne hne_y with hlt | hgt
      · exact Or.inl ⟨hy, hlt, hb⟩
      · exact Or.inr ⟨hy, hgt, hb⟩
  have hP1B_disj : Disjoint P₁ B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1.1 h2.1
  have hbelow_card : (I.filter fun y => bucket y < bucket e).card = P₁.card + B.card := by
    rw [← hbelow, Finset.card_union_of_disjoint hP1B_disj]
  have hP2_eq : P₂ = I.filter fun x => bucket x = bucket e ∧ x < e := by
    ext x; simp only [P₂, Finset.mem_filter]; tauto
  rw [← pow_add, ← pow_add, hlt_card, hinv_insert]
  have hmod : P₁.card + P₂.card + C.card + (inv I + B.card + C.card) + inv I =
      ((I.filter fun y => bucket y < bucket e).card +
        (I.filter fun x => bucket x = bucket e ∧ x < e).card) + 2 * (inv I + C.card) := by
    rw [hbelow_card, ← hP2_eq]
    ring
  rw [hmod]
  exact neg_one_pow_add_mod _ _

private lemma invCount_erase_mul {α : Type*} [DecidableEq α] [LinearOrder α]
    (bucket : α → Fin 3) {I : Finset α} {e : α} (he : e ∈ I) :
    let inv := fun S : Finset α => ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ bucket q.2 < bucket q.1).card
    ((-1 : ℤ) ^ (I.filter (· < e)).card) * ((-1 : ℤ) ^ inv I) * ((-1 : ℤ) ^ inv (I.erase e)) =
      (-1 : ℤ) ^ (((I.erase e).filter fun y => bucket y < bucket e).card +
        ((I.erase e).filter fun x => bucket x = bucket e ∧ x < e).card) := by
  have hnot : e ∉ I.erase e := Finset.notMem_erase e I
  have hfilt : I.filter (· < e) = (I.erase e).filter (· < e) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩, fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩⟩
  have h1 := invCount_insert_mul bucket hnot
  dsimp only at h1 ⊢
  rw [Finset.insert_erase he] at h1
  rwa [hfilt]

private lemma hbSign_pow_neg_one (K : Type*) [Ring K] (d : ℕ) :
    ((-1 : K) ^ d) = (bSign (decide (d % 2 = 1)) : K) := by
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod : d % 2 = 0 := by omega
    simp only [bSign, hmod, show ¬(0 = 1) by decide, decide_false]
    rw [ht, ← two_mul, pow_mul]; norm_num
  · have hmod : d % 2 = 1 := by omega
    simp only [bSign, hmod, decide_true, ite_true]
    rw [ht, pow_succ, pow_mul]; norm_num

/-- Order-preserving embedding `LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N`. -/
private def makeOutLayerEmb {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    (_hN : Antitone N) (hN_out : Antitone N_out)
    (outEmb : Fin (N_out 0) ↪o Fin (N 0))
    (hout_prefix : ∀ r (idx : Fin (N_out r)),
      (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) < N r) :
    LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N where
  toFun e := ⟨e.1, ⟨(outEmb ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN_out (Fin.zero_le e.1))⟩).1,
    hout_prefix e.1 e.2⟩⟩
  inj' := by
    rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
    have hr : r₁ = r₂ := congrArg Sigma.fst heq
    subst hr
    have hi_val : (outEmb ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 (hN_out (Fin.zero_le r₁))⟩ : ℕ) =
        (outEmb ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 (hN_out (Fin.zero_le r₁))⟩ : ℕ) :=
      congrArg (fun p : LayerIdx (k + 1) N => (p.2 : ℕ)) heq
    have hinj := outEmb.injective (Fin.ext hi_val)
    have hi_eq : (i₁ : ℕ) = (i₂ : ℕ) := congrArg (Fin.val : Fin (N_out 0) → ℕ) hinj
    exact congrArg (Sigma.mk r₁) (Fin.ext hi_eq)
  map_rel_iff' := by
    rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [layerIdx_lt_iff] at hlt
        rcases hlt with hr | ⟨rfl, hi⟩
        · exact le_of_lt (by rw [layerIdx_lt_iff]; left; exact hr)
        · have hlt_emb : outEmb ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 (hN_out (Fin.zero_le r₁))⟩ <
              outEmb ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 (hN_out (Fin.zero_le r₁))⟩ := hi
          rw [outEmb.lt_iff_lt] at hlt_emb
          exact le_of_lt (by rw [layerIdx_lt_iff]; right; exact ⟨rfl, hlt_emb⟩)
      · have hr : r₁ = r₂ := congrArg Sigma.fst heq
        subst hr
        have hi_val : (outEmb ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 (hN_out (Fin.zero_le r₁))⟩ : ℕ) =
            (outEmb ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 (hN_out (Fin.zero_le r₁))⟩ : ℕ) :=
          congrArg (fun p : LayerIdx (k + 1) N => (p.2 : ℕ)) heq
        have hinj := outEmb.injective (Fin.ext hi_val)
        have hi_eq : (i₁ : ℕ) = (i₂ : ℕ) := congrArg (Fin.val : Fin (N_out 0) → ℕ) hinj
        have : i₁ = i₂ := Fin.ext hi_eq
        subst this; exact le_rfl
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [layerIdx_lt_iff] at hlt
        rcases hlt with hr | ⟨rfl, hi⟩
        · exact le_of_lt (by rw [layerIdx_lt_iff]; left; exact hr)
        · have hlt_emb : (⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 (hN_out (Fin.zero_le r₁))⟩ : Fin (N_out 0)) <
              ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 (hN_out (Fin.zero_le r₁))⟩ := hi
          rw [← outEmb.lt_iff_lt] at hlt_emb
          exact le_of_lt (by rw [layerIdx_lt_iff]; right; exact ⟨rfl, hlt_emb⟩)
      · rw [heq]

private def towerSplitI {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    (hrk_pos : 0 < N (Fin.last k))
    (bucket : LayerIdx (k + 1) N → Fin 3)
    (outLayerEmb : LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N)
    (I : Finset (LayerIdx (k + 1) N)) :
    Finset (Fin 1) ×
      (Finset {e : LayerIdx (k + 1) N // bucket e = 1} ×
        Finset (LayerIdx (k + 1) N_out)) :=
  (Finset.univ.filter (fun _ : Fin 1 => (⟨Fin.last k, ⟨0, hrk_pos⟩⟩ : LayerIdx (k + 1) N) ∈ I),
   Finset.univ.filter (fun e : {e : LayerIdx (k + 1) N // bucket e = 1} => e.1 ∈ I),
   Finset.univ.filter (fun e : LayerIdx (k + 1) N_out => outLayerEmb e ∈ I))

private def towerJoinI {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    {bucket : LayerIdx (k + 1) N → Fin 3}
    (hrk_pos : 0 < N (Fin.last k))
    (outLayerEmb : LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N)
    (t : Finset (Fin 1) ×
      (Finset {e : LayerIdx (k + 1) N // bucket e = 1} ×
        Finset (LayerIdx (k + 1) N_out))) : Finset (LayerIdx (k + 1) N) :=
  (if (0 : Fin 1) ∈ t.1 then {(⟨Fin.last k, ⟨0, hrk_pos⟩⟩ : LayerIdx (k + 1) N)} else ∅) ∪
  t.2.1.image (fun e => e.1) ∪
  t.2.2.image (fun e => outLayerEmb e)

private lemma towerSplitI_joinI {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    (hrk_pos : 0 < N (Fin.last k))
    (bucket : LayerIdx (k + 1) N → Fin 3)
    (hb_g1 : bucket ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ = 0)
    (outLayerEmb : LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N)
    (hb_out : ∀ e, bucket (outLayerEmb e) = 2)
    (t : Finset (Fin 1) ×
      (Finset {e : LayerIdx (k + 1) N // bucket e = 1} ×
        Finset (LayerIdx (k + 1) N_out))) :
    towerSplitI hrk_pos bucket outLayerEmb (towerJoinI hrk_pos outLayerEmb t) = t := by
  let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
  rcases t with ⟨I1, ⟨I2, I3⟩⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp only [towerSplitI, towerJoinI, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨e, _, heq⟩) | ⟨e, _, heq⟩)
      · split_ifs at h1 with h0
        · exact h0
        · simp at h1
      · have hbuck := e.2; rw [heq, hb_g1] at hbuck; exact absurd hbuck (by decide)
      · have hbuck := hb_out e; rw [heq, hb_g1] at hbuck; exact absurd hbuck (by decide)
    · intro h0; left; left; simp [h0]
  · ext e
    simp only [towerSplitI, towerJoinI, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨e', he', heq⟩) | ⟨e', _, heq⟩)
      · split_ifs at h1 with h0
        · have heq := Finset.mem_singleton.mp h1
          have hbuck := e.2; rw [heq, hb_g1] at hbuck; exact absurd hbuck (by decide)
        · simp at h1
      · have : e' = e := Subtype.ext heq; rwa [← this]
      · have hbuck := e.2; rw [← heq, hb_out e'] at hbuck; exact absurd hbuck (by decide)
    · intro he; left; right; exact ⟨e, he, rfl⟩
  · ext e
    simp only [towerSplitI, towerJoinI, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨e', _, heq⟩) | ⟨e', he', heq⟩)
      · split_ifs at h1 with h0
        · have heq := Finset.mem_singleton.mp h1
          have hbuck := hb_out e; rw [heq, hb_g1] at hbuck; exact absurd hbuck (by decide)
        · simp at h1
      · have hbuck := e'.2; rw [heq, hb_out e] at hbuck; exact absurd hbuck (by decide)
      · have : e' = e := outLayerEmb.injective heq; rwa [← this]
    · intro he; right; exact ⟨e, he, rfl⟩

private lemma towerJoinI_splitI {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    (hrk_pos : 0 < N (Fin.last k))
    (bucket : LayerIdx (k + 1) N → Fin 3)
    (hb_0 : ∀ e, bucket e = 0 ↔ e = ⟨Fin.last k, ⟨0, hrk_pos⟩⟩)
    (outLayerEmb : LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N)
    (hb_2 : ∀ e, bucket e = 2 → ∃ e', outLayerEmb e' = e)
    (I : Finset (LayerIdx (k + 1) N)) :
    towerJoinI hrk_pos outLayerEmb (towerSplitI hrk_pos bucket outLayerEmb I) = I := by
  ext e
  simp only [towerJoinI, towerSplitI, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((h1 | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
    · split_ifs at h1 with h0
      · rw [Finset.mem_singleton.mp h1]; exact h0
      · simp at h1
    · exact he'
    · exact he'
  · intro he
    have hb_lt : (bucket e).1 < 3 := (bucket e).2
    rcases (by omega : (bucket e).1 = 0 ∨ (bucket e).1 = 1 ∨ (bucket e).1 = 2) with hb0 | hb1 | hb2
    · have hb : bucket e = 0 := Fin.ext hb0
      left; left
      have heq := (hb_0 e).mp hb
      rw [heq] at he ⊢; rw [ite_eq_left he, Finset.mem_singleton]
    · have hb : bucket e = 1 := Fin.ext hb1
      left; right; exact ⟨⟨e, hb⟩, he, rfl⟩
    · have hb : bucket e = 2 := Fin.ext hb2
      right
      obtain ⟨e', he'⟩ := hb_2 e hb
      exact ⟨e', he'.symm ▸ he, he'⟩

private lemma towerJoinI_disj {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    (hrk_pos : 0 < N (Fin.last k))
    (bucket : LayerIdx (k + 1) N → Fin 3)
    (hb_g1 : bucket ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ = 0)
    (outLayerEmb : LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N)
    (hb_out : ∀ e, bucket (outLayerEmb e) = 2)
    (I1 : Finset (Fin 1)) (I2 : Finset {e : LayerIdx (k + 1) N // bucket e = 1})
    (I3 : Finset (LayerIdx (k + 1) N_out)) :
    Disjoint
      ((if (0 : Fin 1) ∈ I1 then {(⟨Fin.last k, ⟨0, hrk_pos⟩⟩ : LayerIdx (k + 1) N)} else ∅) ∪
        I2.image (fun e => e.1))
      (I3.image (fun e => outLayerEmb e)) ∧
    Disjoint
      (if (0 : Fin 1) ∈ I1 then {(⟨Fin.last k, ⟨0, hrk_pos⟩⟩ : LayerIdx (k + 1) N)} else ∅)
      (I2.image (fun e => e.1)) := by
  constructor
  · rw [Finset.disjoint_left]
    intro e ha hb
    rcases Finset.mem_image.mp hb with ⟨e3, _, rfl⟩
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · split_ifs at ha1 with h0
      · have hbuck := hb_out e3
        have heq : outLayerEmb e3 = ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ := Finset.mem_singleton.mp ha1
        rw [heq, hb_g1] at hbuck
        exact absurd hbuck (by decide)
      · simp at ha1
    · rcases Finset.mem_image.mp ha2 with ⟨e2, _, heq⟩
      have hbuck := e2.2; rw [heq, hb_out e3] at hbuck; exact absurd hbuck (by decide)
  · rw [Finset.disjoint_left]
    intro e ha1 ha2
    rcases Finset.mem_image.mp ha2 with ⟨e2, _, rfl⟩
    split_ifs at ha1 with h0
    · have hbuck := e2.2
      have heq : (e2 : LayerIdx (k + 1) N) = ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ := Finset.mem_singleton.mp ha1
      rw [heq, hb_g1] at hbuck
      exact absurd hbuck (by decide)
    · simp at ha1

private lemma towerJoinI_card {k : ℕ} {N N_out : Fin (k + 1) → ℕ}
    (hrk_pos : 0 < N (Fin.last k))
    (bucket : LayerIdx (k + 1) N → Fin 3)
    (hb_g1 : bucket ⟨Fin.last k, ⟨0, hrk_pos⟩⟩ = 0)
    (outLayerEmb : LayerIdx (k + 1) N_out ↪o LayerIdx (k + 1) N)
    (hb_out : ∀ e, bucket (outLayerEmb e) = 2)
    (I1 : Finset (Fin 1)) (I2 : Finset {e : LayerIdx (k + 1) N // bucket e = 1})
    (I3 : Finset (LayerIdx (k + 1) N_out)) :
    (towerJoinI hrk_pos outLayerEmb (I1, I2, I3)).card = I1.card + I2.card + I3.card := by
  have ⟨hd1, hd2⟩ := towerJoinI_disj hrk_pos bucket hb_g1 outLayerEmb hb_out I1 I2 I3
  have h1 : (if (0 : Fin 1) ∈ I1 then
      ({(⟨Fin.last k, ⟨0, hrk_pos⟩⟩ : LayerIdx (k + 1) N)} : Finset (LayerIdx (k + 1) N)) else ∅).card =
      I1.card := by
    by_cases h0 : (0 : Fin 1) ∈ I1
    · have hI1 : I1 = {0} := by ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [ite_eq_left h0, hI1]; simp
    · have hI1 : I1 = ∅ := by ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
      rw [ite_eq_right h0, hI1]; simp
  rw [towerJoinI, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, h1,
    Finset.card_image_of_injective _ Subtype.coe_injective,
    Finset.card_image_of_injective _ outLayerEmb.injective]

lemma tower_divPow_split_coeff {m m' : ℕ}
    (S : Finset (Fin m)) (eS : Fin S.card ≃ {a : Fin m // a ∈ S})
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v : Fin m → L') (r : ℕ) (hv_zero : ∀ a, a ∉ S → v a = 0)
    (vS : Fin S.card → L') (hvS : ∀ j, vS j = v (eS j).1)
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) :
    ∀ g : Finset (Fin m) → L',
    let joinM := fiberJoinM eS eI
    ∑ J ∈ (joinM (M1, M2)).powerset, (divPow v r).coeff J * g (joinM (M1, M2) \ J) =
      ∑ J1 ∈ M1.powerset, (divPow vS r).coeff J1 * g (joinM (M1 \ J1, M2)) := by
  intro g joinM
  have hsub : M1.powerset.image (fun J1 => J1.image fun j => (eS j).1) ⊆ (joinM (M1, M2)).powerset := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨J1, hJ1, rfl⟩
    rw [Finset.mem_powerset] at hJ1 ⊢
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hJ1 hj, rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun J1 hJ1 => ?_
      rw [fiberJoinM_sdiff_S eS eI M1 M2 J1]
      congr 1
      rw [divPow_coeff, divPow_coeff]
      have hinj : Function.Injective (fun j : Fin S.card => (eS j).1) :=
        fun a b h => eS.injective (Subtype.ext h)
      rw [Finset.card_image_of_injective _ hinj, Finset.prod_image (fun a _ b _ h => hinj h)]
      split_ifs
      · exact Finset.prod_congr rfl fun j _ => (hvS j).symm
      · rfl
    · intro A _ B _ hAB
      dsimp only at hAB
      ext j
      have hmem : (eS j).1 ∈ A.image (fun j => (eS j).1) ↔ (eS j).1 ∈ B.image (fun j => (eS j).1) := by
        rw [hAB]
      simp only [Finset.mem_image] at hmem
      constructor
      · intro hj
        rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
        rwa [← eS.injective (Subtype.ext heq)]
      · intro hj
        rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
        rwa [← eS.injective (Subtype.ext heq)]
  · intro J hJ hnot
    rw [divPow_coeff]
    split_ifs with hcard
    · by_cases hJS : ∀ a ∈ J, a ∈ S
      · exfalso
        let J1 : Finset (Fin S.card) := Finset.univ.filter (fun j => (eS j).1 ∈ J)
        have hJ1_sub : J1 ⊆ M1 := by
          intro j hj
          have hJM : (eS j).1 ∈ joinM (M1, M2) := Finset.mem_powerset.mp hJ (Finset.mem_filter.mp hj).2
          have hsp := fiberSplitM_joinM eS eI (M1, M2)
          have hj1 : j ∈ (fiberSplitM eS eI (joinM (M1, M2))).1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hJM⟩
          simpa [joinM, hsp] using hj1
        have hJeq : J1.image (fun j => (eS j).1) = J := by
          ext a
          simp only [Finset.mem_image, J1, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro ha; exact ⟨eS.symm ⟨a, hJS a ha⟩, by simp [ha], by simp⟩
        exact hnot (Finset.mem_image.mpr ⟨J1, Finset.mem_powerset.mpr hJ1_sub, hJeq⟩)
      · push Not at hJS
        obtain ⟨a, haJ, haS⟩ := hJS
        rw [Finset.prod_eq_zero haJ (hv_zero a haS), zero_mul]
    · rw [zero_mul]

lemma tower_divPow_pow_split_coeff {m m' : ℕ}
    (S : Finset (Fin m)) (eS : Fin S.card ≃ {a : Fin m // a ∈ S})
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v : Fin m → L') (r d : ℕ) (hv_zero : ∀ a, a ∉ S → v a = 0)
    (vS : Fin S.card → L') (hvS : ∀ j, vS j = v (eS j).1)
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) :
    ∀ g : Finset (Fin m) → L',
    let joinM := fiberJoinM eS eI
    ∑ J ∈ (joinM (M1, M2)).powerset, ((divPow v r) ^ d).coeff J * g (joinM (M1, M2) \ J) =
      ∑ J1 ∈ M1.powerset, ((divPow vS r) ^ d).coeff J1 * g (joinM (M1 \ J1, M2)) := by
  intro g joinM
  rw [divPow_pow_succ_eq_coeff, divPow_pow_succ_eq_coeff]
  simp_rw [SqZeroAlg.smul_coeff, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact tower_divPow_split_coeff S eS eI v (d * r) hv_zero vS hvS M1 M2 g

lemma tower_divPow_out_split_coeff {m m' : ℕ}
    (S : Finset (Fin m)) (eS : Fin S.card ≃ {a : Fin m // a ∈ S})
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v_out : Fin m → L') (r : ℕ) (hv_in : ∀ a ∈ S, v_out a = 0)
    (u' : Fin m' → L') (hu' : ∀ j, u' j = v_out (eI j).1)
    (M1 : Finset (Fin S.card)) (M2 : Finset (Fin m')) :
    ∀ g : Finset (Fin m) → L',
    let joinM := fiberJoinM eS eI
    ∑ J ∈ (joinM (M1, M2)).powerset, (divPow v_out r).coeff J * g (joinM (M1, M2) \ J) =
      ∑ J2 ∈ M2.powerset, (divPow u' r).coeff J2 * g (joinM (M1, M2 \ J2)) := by
  intro g joinM
  have hsub : M2.powerset.image (fun J2 => J2.image fun j => (eI j).1) ⊆ (joinM (M1, M2)).powerset := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨J2, hJ2, rfl⟩
    rw [Finset.mem_powerset] at hJ2 ⊢
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hJ2 hj, rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun J2 hJ2 => ?_
      rw [fiberJoinM_sdiff_I eS eI M1 M2 J2]
      congr 1
      rw [divPow_coeff, divPow_coeff]
      have hinj : Function.Injective (fun j : Fin m' => (eI j).1) :=
        fun a b h => eI.injective (Subtype.ext h)
      rw [Finset.card_image_of_injective _ hinj, Finset.prod_image (fun a _ b _ h => hinj h)]
      split_ifs
      · exact Finset.prod_congr rfl fun j _ => (hu' j).symm
      · rfl
    · intro A _ B _ hAB
      dsimp only at hAB
      ext j
      have hmem : (eI j).1 ∈ A.image (fun j => (eI j).1) ↔ (eI j).1 ∈ B.image (fun j => (eI j).1) := by
        rw [hAB]
      simp only [Finset.mem_image] at hmem
      constructor
      · intro hj
        rcases hmem.mp ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
        rwa [← eI.injective (Subtype.ext heq)]
      · intro hj
        rcases hmem.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', heq⟩
        rwa [← eI.injective (Subtype.ext heq)]
  · intro J hJ hnot
    rw [divPow_coeff]
    split_ifs with hcard
    · by_cases hJout : ∀ a ∈ J, a ∉ S
      · exfalso
        let J2 : Finset (Fin m') := Finset.univ.filter (fun j => (eI j).1 ∈ J)
        have hJ2_sub : J2 ⊆ M2 := by
          intro j hj
          have hJM : (eI j).1 ∈ joinM (M1, M2) := Finset.mem_powerset.mp hJ (Finset.mem_filter.mp hj).2
          have hsp := fiberSplitM_joinM eS eI (M1, M2)
          have hj2 : j ∈ (fiberSplitM eS eI (joinM (M1, M2))).2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hJM⟩
          simpa [joinM, hsp] using hj2
        have hJeq : J2.image (fun j => (eI j).1) = J := by
          ext a
          simp only [Finset.mem_image, J2, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro ha; exact ⟨eI.symm ⟨a, hJout a ha⟩, by simp [ha], by simp⟩
        exact hnot (Finset.mem_image.mpr ⟨J2, Finset.mem_powerset.mpr hJ2_sub, hJeq⟩)
      · push Not at hJout
        obtain ⟨a, haJ, haS⟩ := hJout
        rw [Finset.prod_eq_zero haJ (hv_in a haS), zero_mul]
    · rw [zero_mul]

set_option maxHeartbeats 400000 in
/-- Step 5 of Lemma `lem:fiber`: cohomology vanishing of the leading differential `tD0`
    in weights `h < |S| + 1 - p^k + b'` via 3-factor `tensorComp` in `GradedComp L' (p^(k+1))`. -/
lemma leading_tD0_vanishes {p k m m' : ℕ} [CharP L' p] (hp : p.Prime)
    {N N_out : Fin (k + 1) → ℕ} (hN : Antitone N) (hN_out : Antitone N_out)
    (hrk_pos : 0 < N (Fin.last k))
    (S : Finset (Fin m)) (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (v' : Fin (N 0) → Fin m → L') (isIn : Fin (N 0) → Bool)
    (u_out : Fin (N_out 0) → Fin m' → L')
    (hS_supp : ∀ a : Fin m, a ∈ S ↔ v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ a ≠ 0)
    (his0 : isIn ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ = true)
    (outEmb : Fin (N_out 0) ↪o Fin (N 0))
    (hout_false : ∀ idx : Fin (N_out 0), isIn (outEmb idx) = false)
    (hout_prefix : ∀ r (idx : Fin (N_out r)),
      (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) < N r)
    (hout_surj : ∀ r (j : Fin (N r)),
      isIn ⟨j.1, Nat.lt_of_lt_of_le j.2 (hN (Fin.zero_le r))⟩ = false →
      ∃ idx : Fin (N_out r),
        (outEmb ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (hN_out (Fin.zero_le r))⟩ : ℕ) = j.1)
    (hu_out_eq : ∀ idx : Fin (N_out 0), u_out idx = projOut eI (v' (outEmb idx)))
    (b' : ℤ)
    (hC0 : ∀ h < b', TCohomVanishes p k (towerDiff p k hN_out u_out 0) h) :
    let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
    let isInE : LayerIdx (k + 1) N → Bool := fun e =>
      isIn ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    let v_out : Fin (N 0) → Fin m → L' := fun i a => if a ∈ S then 0 else v' i a
    let tD0 : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
      (TowerMod.mulALin (divPow (v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ∘ₗ
          TowerMod.eps g₁ +
        TowerMod.mulALin ((divPow (v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1)) ∘ₗ
          TowerMod.iota g₁) +
      ∑ e : LayerIdx (k + 1) N,
        if isInE e = false then
          TowerMod.mulALin (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))) ∘ₗ
            TowerMod.eps e
        else 0
    ∀ h < (S.card : ℤ) + 1 - (p ^ k : ℤ) + b', TCohomVanishes p k tD0 h := by
  intro g₁ isInE v_out tD0
  let Lvec : Fin m → L' := v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩
  have hLvec_zero_out : ∀ a, a ∉ S → Lvec a = 0 := fun a ha => by
    by_contra hne; exact ha ((hS_supp a).mpr hne)
  let bucket : LayerIdx (k + 1) N → Fin 3 := fun e =>
    if e = g₁ then 0
    else if isInE e = true then 1
    else 2
  have hb_g1 : bucket g₁ = 0 := by simp [bucket]
  have hb_0 : ∀ e, bucket e = 0 ↔ e = g₁ := fun e => by
    dsimp only [bucket]
    split_ifs <;> simp_all
  let outLayerEmb := makeOutLayerEmb hN hN_out outEmb hout_prefix
  have hb_out : ∀ e, bucket (outLayerEmb e) = 2 := by
    intro ⟨r, i⟩
    have hfalse : isInE (outLayerEmb ⟨r, i⟩) = false := by
      change isIn (outEmb ⟨i.1, _⟩) = false
      exact hout_false _
    have hne : outLayerEmb ⟨r, i⟩ ≠ g₁ := by
      intro heq
      have h1 := congrArg isInE heq
      rw [hfalse] at h1
      have hg : isInE g₁ = true := his0
      rw [hg] at h1
      exact Bool.false_ne_true h1
    dsimp only [bucket]
    rw [ite_eq_right hne, ite_eq_right (by simp [hfalse])]
  have hb_2 : ∀ e, bucket e = 2 → ∃ e', outLayerEmb e' = e := by
    rintro ⟨r, j⟩ hb2
    have hfalse : isInE ⟨r, j⟩ = false := by
      dsimp only [bucket] at hb2
      split_ifs at hb2 with h1 h2
      · cases hb2
      · cases hb2
      · cases h : isInE ⟨r, j⟩ <;> simp_all
    obtain ⟨idx, hidx⟩ := hout_surj r j hfalse
    refine ⟨⟨r, idx⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hidx))
  let eS : Fin S.card ≃ {a : Fin m // a ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let vS : Fin S.card → L' := fun j => Lvec (eS j).1
  have hvS : ∀ j : Fin S.card, vS j ≠ 0 := fun j => (hS_supp (eS j).1).mp (eS j).2
  let _ : DecidableEq {e : LayerIdx (k + 1) N // bucket e = 1} := Classical.decEq _
  let _ : DecidableEq (LayerIdx (k + 1) N_out) := Classical.decEq _
  let C_one : GradedComp L' (p ^ (k + 1)) (Finset (Fin S.card) × Finset (Fin 1)) :=
    { wt := fun q => dpStringWeight p k q.1 q.2
      par := fun q => decide (q.2.card % 2 = 1)
      d := dpStringDiff p k vS
      d_sq := dpStringDiff_sq hp vS
      d_shift := fun h b x hx q hq => by
        rcases hq with hwt | hpar
        · have h1 := dpStringDiff_isWeight hp.one_le vS (h := h) (x := x) fun M₁ I₁ hne =>
            hx (M₁, I₁) (Or.inl hne)
          exact h1 q.1 q.2 (by simpa using hwt)
        · rw [dpStringDiff_apply, Pi.add_apply, ExtMod.mulA_apply, ExtMod.mulA_apply]
          have hzero1 : ∀ J ∈ q.1.powerset,
              (divPow vS (p ^ k)).coeff J * ExtMod.eps 0 x (q.1 \ J, q.2) = 0 := fun J _ => by
            rw [ExtMod.eps_apply]
            split_ifs with h0
            · have hcard : decide ((q.2.erase 0).card % 2 = 1) ≠ b := by
                have h2 := Finset.card_erase_add_one h0
                intro heq; apply hpar
                cases b <;> simp_all <;> omega
              rw [hx (q.1 \ J, q.2.erase 0) (Or.inr hcard), mul_zero, mul_zero]
            · rw [mul_zero]
          have hzero2 : ∀ J ∈ q.1.powerset,
              ((divPow vS (p ^ k)) ^ (p - 1)).coeff J * ExtMod.iota 0 x (q.1 \ J, q.2) = 0 := fun J _ => by
            rw [ExtMod.iota_apply]
            split_ifs with h0
            · rw [mul_zero]
            · have hcard : decide ((insert 0 q.2).card % 2 = 1) ≠ b := by
                have h2 := Finset.card_insert_of_notMem h0
                intro heq; apply hpar
                cases b <;> simp_all <;> omega
              rw [hx (q.1 \ J, insert 0 q.2) (Or.inr hcard), mul_zero, mul_zero]
          rw [Finset.sum_eq_zero hzero1, Finset.sum_eq_zero hzero2, zero_add] }
  let C_mid : GradedComp L' (p ^ (k + 1)) (Finset {e : LayerIdx (k + 1) N // bucket e = 1}) :=
    { wt := fun I₂ => ∑ e ∈ I₂, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1.1 : ℕ) : ℤ))
      par := fun I₂ => decide (I₂.card % 2 = 1)
      d := 0
      d_sq := fun _ => rfl
      d_shift := fun _ _ _ _ _ _ => rfl }
  let C_zero : GradedComp L' (p ^ (k + 1)) (Finset (Fin m') × Finset (LayerIdx (k + 1) N_out)) :=
    { wt := fun q => towerWeight p k q.1 q.2
      par := fun q => decide (q.2.card % 2 = 1)
      d := towerDiff p k hN_out u_out 0
      d_sq := towerDiff_sq hp hN_out u_out 0
      d_shift := fun h b x hx q hq => by
        rcases hq with hwt | hpar
        · have h1 := towerDiff_isWeight hp.one_le hN_out u_out 0 (h := h) (x := x) fun M₂ I₃ hne =>
            hx (M₂, I₃) (Or.inl hne)
          exact h1 q.1 q.2 (by simpa using hwt)
        · rw [towerDiff_apply]
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [TowerMod.mulA_apply]
          refine Finset.sum_eq_zero fun J _ => ?_
          rw [TowerMod.eps_apply]
          split_ifs with he
          · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
            apply hx _ (Or.inr ?_)
            have hcard : decide ((q.2.erase e).card % 2 = 1) ≠ b := by
              have h2 := Finset.card_erase_add_one he
              intro heq; apply hpar
              cases b <;> simp_all <;> omega
            dsimp only
            convert hcard
          · rw [mul_zero] }
  let C_tot := tensorComp C_one (tensorComp C_mid C_zero)
  let splitM := fiberSplitM eS eI
  let joinM := fiberJoinM eS eI
  let splitI := towerSplitI hrk_pos bucket outLayerEmb
  let joinI := towerJoinI (bucket := bucket) hrk_pos outLayerEmb
  let idxEquiv : (Finset (Fin m) × Finset (LayerIdx (k + 1) N)) ≃
      ((Finset (Fin S.card) × Finset (Fin 1)) ×
       (Finset {e : LayerIdx (k + 1) N // bucket e = 1} ×
         (Finset (Fin m') × Finset (LayerIdx (k + 1) N_out)))) :=
    { toFun := fun q => (((splitM q.1).1, (splitI q.2).1),
                         ((splitI q.2).2.1, ((splitM q.1).2, (splitI q.2).2.2)))
      invFun := fun t => (joinM (t.1.1, t.2.2.1), joinI (t.1.2, t.2.1, t.2.2.2))
      left_inv := fun ⟨M, I⟩ =>
        Prod.ext (fiberJoinM_splitM eS eI M)
          (towerJoinI_splitI hrk_pos bucket hb_0 outLayerEmb hb_2 I)
      right_inv := fun ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩ => by
        have hM := fiberSplitM_joinM eS eI (M1, M2)
        have hI := towerSplitI_joinI hrk_pos bucket hb_g1 outLayerEmb hb_out (I1, I2, I3)
        dsimp only [splitM, joinM, splitI, joinI]
        rw [hM, hI] }
  have hwt_idx : ∀ q, C_tot.wt (idxEquiv q) = towerWeight p k q.1 q.2 := by
    intro ⟨M, I⟩
    have hM : (splitM M).1.card + (splitM M).2.card = M.card := by
      rw [← fiberJoinM_card eS eI, fiberJoinM_splitM]
    let t := splitI I
    have hI_eq : I = joinI (t.1, t.2.1, t.2.2) :=
      (towerJoinI_splitI hrk_pos bucket hb_0 outLayerEmb hb_2 I).symm
    have ⟨hd1, hd2⟩ := towerJoinI_disj hrk_pos bucket hb_g1 outLayerEmb hb_out t.1 t.2.1 t.2.2
    have hsum_I1 : ∑ e ∈ (if (0 : Fin 1) ∈ t.1 then ({g₁} : Finset (LayerIdx (k + 1) N)) else ∅),
        ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) =
        ((p : ℤ) - 2) * (p ^ k : ℤ) * (t.1.card : ℤ) := by
      by_cases h0 : (0 : Fin 1) ∈ t.1
      · have ht1 : t.1 = {0} := by ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
        rw [ite_eq_left h0, Finset.sum_singleton, ht1, Finset.card_singleton]
        change ((p ^ (k + 1) : ℤ) - 2 * (p ^ ((Fin.last k : Fin (k + 1)) : ℕ) : ℤ)) = _
        rw [Fin.val_last k, pow_succ']; push_cast; ring
      · have ht1 : t.1 = ∅ := by ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
        rw [ite_eq_right h0, Finset.sum_empty, ht1, Finset.card_empty]; simp
    have hsum_I : ∑ e ∈ I, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ)) =
        ((p : ℤ) - 2) * (p ^ k : ℤ) * (t.1.card : ℤ) +
        (∑ e ∈ t.2.1, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1.1 : ℕ) : ℤ))) +
        (∑ e ∈ t.2.2, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1 : ℕ) : ℤ))) := by
      conv_lhs => rw [hI_eq]
      dsimp only [joinI, towerJoinI]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, hsum_I1,
        Finset.sum_image (fun a _ b _ h => Subtype.coe_injective h),
        Finset.sum_image (fun a _ b _ h => outLayerEmb.injective h)]
      rfl
    change dpStringWeight p k (splitM M).1 t.1 +
      ((∑ e ∈ t.2.1, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1.1 : ℕ) : ℤ))) +
        towerWeight p k (splitM M).2 t.2.2) = towerWeight p k M I
    unfold dpStringWeight towerWeight
    rw [hsum_I, ← hM]
    push_cast
    ring
  let invCount : Finset (LayerIdx (k + 1) N) → ℕ := fun I =>
    ((I ×ˢ I).filter fun q => q.1 < q.2 ∧ bucket q.2 < bucket q.1).card
  let reorderSign : Finset (LayerIdx (k + 1) N) → ℤ := fun I => (-1 : ℤ) ^ invCount I
  let T_eq : TowerMod L' m (k + 1) N ≃ₗ[L']
      (((Finset (Fin S.card) × Finset (Fin 1)) ×
        (Finset {e : LayerIdx (k + 1) N // bucket e = 1} ×
          (Finset (Fin m') × Finset (LayerIdx (k + 1) N_out)))) → L') :=
    { toFun := fun x t => (reorderSign (idxEquiv.symm t).2 : L') * x (idxEquiv.symm t)
      invFun := fun y q => (reorderSign q.2 : L') * y (idxEquiv q)
      map_add' := fun x y => by ext t; simp [mul_add]
      map_smul' := fun r x => by ext t; simp [smul_eq_mul]; ring
      left_inv := fun x => by
        ext q
        simp only
        have hsq : (reorderSign q.2 : L') * (reorderSign q.2 : L') = 1 := by
          dsimp only [reorderSign]
          rw [← Int.cast_mul, ← pow_add, ← two_mul]
          norm_cast
          simp [pow_mul]
        rw [idxEquiv.symm_apply_apply, ← mul_assoc, hsq, one_mul]
      right_inv := fun y => by
        ext t
        simp only
        have hsq : (reorderSign (idxEquiv.symm t).2 : L') * (reorderSign (idxEquiv.symm t).2 : L') = 1 := by
          dsimp only [reorderSign]
          rw [← Int.cast_mul, ← pow_add, ← two_mul]
          norm_cast
          simp [pow_mul]
        rw [idxEquiv.apply_symm_apply, ← mul_assoc, hsq, one_mul] }
  have hTeq_conj : ∀ x : TowerMod L' m (k + 1) N, T_eq (tD0 x) = C_tot.d (T_eq x) := by
    intro x
    ext ⟨⟨M1, I1⟩, ⟨I2, ⟨M2, I3⟩⟩⟩
    let M := joinM (M1, M2)
    let I := joinI (I1, I2, I3)
    have hidx_symm : idxEquiv.symm ((M1, I1), (I2, (M2, I3))) = (M, I) := rfl
    change (reorderSign I : L') * tD0 x (M, I) = C_tot.d (T_eq x) ((M1, I1), (I2, (M2, I3)))
    have hRHS : C_tot.d (T_eq x) ((M1, I1), (I2, (M2, I3))) =
        (ExtMod.mulA (divPow vS (p ^ k)) (ExtMod.eps 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1) +
         ExtMod.mulA ((divPow vS (p ^ k)) ^ (p - 1)) (ExtMod.iota 0 (fun p => T_eq x (p, (I2, (M2, I3))))) (M1, I1)) +
        (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
          ∑ e₃ : LayerIdx (k + 1) N_out,
            TowerMod.mulA
              (divPow (u_out ⟨e₃.2.1, Nat.lt_of_lt_of_le e₃.2.2 (hN_out (Fin.zero_le e₃.1))⟩) (p ^ (e₃.1 : ℕ)))
              (TowerMod.eps e₃ (fun p => T_eq x ((M1, I1), (I2, p)))) (M2, I3) := by
      change C_one.d (fun p => T_eq x (p, (I2, (M2, I3)))) (M1, I1) +
        (bSign (C_one.par (M1, I1)) : L') *
          (0 + (bSign (C_mid.par I2) : L') * C_zero.d (fun p => T_eq x ((M1, I1), (I2, p))) (M2, I3)) = _
      rw [zero_add, ← mul_assoc]
      dsimp only [C_one, C_mid, C_zero]
      congr 2
      rw [towerDiff_apply]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_apply]
    have hLHS : tD0 x (M, I) =
        (TowerMod.mulA (divPow Lvec (p ^ k)) (TowerMod.eps g₁ x) (M, I) +
         TowerMod.mulA ((divPow Lvec (p ^ k)) ^ (p - 1)) (TowerMod.iota g₁ x) (M, I)) +
        ∑ e₃ : LayerIdx (k + 1) N_out,
          TowerMod.mulA
            (divPow (v_out ⟨(outLayerEmb e₃).2.1,
              Nat.lt_of_lt_of_le (outLayerEmb e₃).2.2 (hN (Fin.zero_le (outLayerEmb e₃).1))⟩)
              (p ^ ((outLayerEmb e₃).1 : ℕ)))
            (TowerMod.eps (outLayerEmb e₃) x) (M, I) := by
      dsimp only [tD0]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        TowerMod.mulALin_apply, Pi.add_apply, Finset.sum_apply]
      congr 1
      have hf0 : ∀ e : LayerIdx (k + 1) N, isInE e ≠ false →
          (if isInE e = false then
            TowerMod.mulALin (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
              (p ^ (e.1 : ℕ))) ∘ₗ TowerMod.eps e
          else 0) x (M, I) = 0 := fun e he => by rw [ite_eq_right he]; rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : LayerIdx (k + 1) N => isInE e = false)]
      rw [Finset.sum_eq_zero (fun e he => hf0 e (Finset.mem_filter.mp he).2), add_zero]
      symm
      refine Finset.sum_nbij outLayerEmb ?_ ?_ ?_ ?_
      · intro ⟨r, i⟩ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hout_false _
      · intro a _ b _ hab; exact outLayerEmb.injective hab
      · rintro ⟨r, j⟩ hj
        have hfalse : isInE ⟨r, j⟩ = false := (Finset.mem_filter.mp hj).2
        obtain ⟨idx, hidx⟩ := hout_surj r j hfalse
        exact ⟨⟨r, idx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Sigma.ext rfl (heq_of_eq (Fin.ext hidx))⟩
      · intro e₃ _
        have hfalse : isInE (outLayerEmb e₃) = false := hout_false _
        rw [ite_eq_left hfalse]; rfl
    rw [hLHS, hRHS, mul_add, mul_add]
    have hg1_mem : g₁ ∈ I ↔ (0 : Fin 1) ∈ I1 := by
      have hsp := congrArg Prod.fst (towerSplitI_joinI hrk_pos bucket hb_g1 outLayerEmb hb_out (I1, I2, I3))
      change (Finset.univ.filter fun _ : Fin 1 => g₁ ∈ I) = I1 at hsp
      have h0 := Finset.ext_iff.mp hsp 0
      rw [Finset.mem_filter] at h0
      exact ⟨fun h => h0.mp ⟨Finset.mem_univ 0, h⟩, fun h => (h0.mpr h).2⟩
    have hg1_erase : I.erase g₁ = joinI (I1.erase 0, I2, I3) := by
      ext e
      simp only [I, joinI, towerJoinI, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, (h1 | h2) | h3⟩
        · split_ifs at h1 with h0
          · exact absurd (Finset.mem_singleton.mp h1) hne
          · simp at h1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rintro ((h1 | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
        · simp at h1
        · exact ⟨fun h => by have hbuck := e'.2; rw [h, hb_g1] at hbuck; exact absurd hbuck (by decide),
            Or.inl (Or.inr ⟨e', he', rfl⟩)⟩
        · exact ⟨fun h => by have hbuck := hb_out e'; rw [h, hb_g1] at hbuck; exact absurd hbuck (by decide),
            Or.inr ⟨e', he', rfl⟩⟩
    have hg1_insert : insert g₁ I = joinI (insert 0 I1, I2, I3) := by
      have h0ins : (0 : Fin 1) ∈ insert 0 I1 := Finset.mem_insert_self 0 I1
      dsimp only [I, joinI, towerJoinI]
      rw [ite_eq_left h0ins]
      by_cases h0 : (0 : Fin 1) ∈ I1
      · rw [ite_eq_left h0]
        ext e; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
      · rw [ite_eq_right h0, Finset.empty_union]
        ext e; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
    have hsign_0 : ExtMod.extSign (0 : Fin 1) I1 = 1 := by
      unfold ExtMod.extSign; have : I1.filter (· < (0 : Fin 1)) = ∅ := by ext a; simp
      rw [this, Finset.card_empty, pow_zero]
    have hsign_g1_erase : g₁ ∈ I →
        (reorderSign I : L') * (TowerMod.extSign g₁ I : L') = (reorderSign (I.erase g₁) : L') := by
      intro hg1
      have hmul := invCount_erase_mul bucket hg1
      have hf1 : (I.erase g₁).filter (fun y => bucket y < bucket g₁) = ∅ := by
        ext y; simp [hb_g1]
      have hf2 : (I.erase g₁).filter (fun x => bucket x = bucket g₁ ∧ x < g₁) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, hb_g1, hb_0, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨hne, _⟩, rfl, _⟩; exact hne rfl
      rw [hf1, hf2, Finset.card_empty, add_zero, pow_zero] at hmul
      have hmulL : (TowerMod.extSign g₁ I : L') * (reorderSign I : L') * (reorderSign (I.erase g₁) : L') = 1 := by
        have hm := congrArg (Int.cast : ℤ → L') hmul
        simpa [TowerMod.extSign, reorderSign, invCount] using hm
      have hsq : (reorderSign (I.erase g₁) : L') * (reorderSign (I.erase g₁) : L') = 1 := by
        dsimp only [reorderSign]; rw [← Int.cast_mul, ← pow_add, ← two_mul]; norm_cast; simp [pow_mul]
      calc (reorderSign I : L') * (TowerMod.extSign g₁ I : L')
          = (reorderSign I : L') * (TowerMod.extSign g₁ I : L') *
              ((reorderSign (I.erase g₁) : L') * (reorderSign (I.erase g₁) : L')) := by rw [hsq, mul_one]
        _ = ((TowerMod.extSign g₁ I : L') * (reorderSign I : L') * (reorderSign (I.erase g₁) : L')) *
              (reorderSign (I.erase g₁) : L') := by ring
        _ = 1 * (reorderSign (I.erase g₁) : L') := by rw [hmulL]
        _ = (reorderSign (I.erase g₁) : L') := one_mul _
    have hsign_g1_insert : g₁ ∉ I →
        (reorderSign I : L') * (TowerMod.extSign g₁ I : L') = (reorderSign (insert g₁ I) : L') := by
      intro hg1
      have hmul := invCount_insert_mul bucket hg1
      have hf1 : I.filter (fun y => bucket y < bucket g₁) = ∅ := by
        ext y; simp [hb_g1]
      have hf2 : I.filter (fun x => bucket x = bucket g₁ ∧ x < g₁) = ∅ := by
        ext x; simp only [Finset.mem_filter, hb_g1, hb_0, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl, _⟩; exact hg1 hx
      rw [hf1, hf2, Finset.card_empty, add_zero, pow_zero] at hmul
      have hmulL : (TowerMod.extSign g₁ I : L') * (reorderSign (insert g₁ I) : L') * (reorderSign I : L') = 1 := by
        have hm := congrArg (Int.cast : ℤ → L') hmul
        simpa [TowerMod.extSign, reorderSign, invCount] using hm
      have hsq : (reorderSign (insert g₁ I) : L') * (reorderSign (insert g₁ I) : L') = 1 := by
        dsimp only [reorderSign]; rw [← Int.cast_mul, ← pow_add, ← two_mul]; norm_cast; simp [pow_mul]
      calc (reorderSign I : L') * (TowerMod.extSign g₁ I : L')
          = (reorderSign I : L') * (TowerMod.extSign g₁ I : L') *
              ((reorderSign (insert g₁ I) : L') * (reorderSign (insert g₁ I) : L')) := by rw [hsq, mul_one]
        _ = ((TowerMod.extSign g₁ I : L') * (reorderSign (insert g₁ I) : L') * (reorderSign I : L')) *
              (reorderSign (insert g₁ I) : L') := by ring
        _ = (reorderSign (insert g₁ I) : L') := by rw [hmulL, one_mul]
    congr 1
    · congr 1
      · rw [TowerMod.mulA_apply, ExtMod.mulA_apply, Finset.mul_sum]
        have h1 := tower_divPow_split_coeff S eS eI Lvec (p ^ k) hLvec_zero_out vS (fun _ => rfl) M1 M2
          (fun M' => (reorderSign I : L') * TowerMod.eps g₁ x (M', I))
        have h1' : (∑ J ∈ M.powerset, (reorderSign I : L') *
            ((divPow Lvec (p ^ k)).coeff J * TowerMod.eps g₁ x (M \ J, I))) =
            ∑ J ∈ M.powerset, (divPow Lvec (p ^ k)).coeff J *
              ((reorderSign I : L') * TowerMod.eps g₁ x (M \ J, I)) :=
          Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        rw [h1', h1]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        rw [TowerMod.eps_apply, ExtMod.eps_apply]
        by_cases h0 : (0 : Fin 1) ∈ I1
        · have hg1I : g₁ ∈ I := hg1_mem.mpr h0
          rw [ite_eq_left hg1I, ite_eq_left h0, hsign_0, Int.cast_one, one_mul]
          change (divPow vS (p ^ k)).coeff J1 *
              ((reorderSign I : L') * ((TowerMod.extSign g₁ I : L') * x (joinM (M1 \ J1, M2), I.erase g₁))) =
            (divPow vS (p ^ k)).coeff J1 *
              ((reorderSign (joinI (I1.erase 0, I2, I3)) : L') *
                x (joinM (M1 \ J1, M2), joinI (I1.erase 0, I2, I3)))
          rw [← mul_assoc (reorderSign I : L'), hsign_g1_erase hg1I, hg1_erase]
        · have hng1 : g₁ ∉ I := mt hg1_mem.mp h0
          rw [ite_eq_right hng1, ite_eq_right h0]
          ring
      · rw [TowerMod.mulA_apply, ExtMod.mulA_apply, Finset.mul_sum]
        have h1 := tower_divPow_pow_split_coeff S eS eI Lvec (p ^ k) (p - 1) hLvec_zero_out vS
          (fun _ => rfl) M1 M2 (fun M' => (reorderSign I : L') * TowerMod.iota g₁ x (M', I))
        have h1' : (∑ J ∈ M.powerset, (reorderSign I : L') *
            (((divPow Lvec (p ^ k)) ^ (p - 1)).coeff J * TowerMod.iota g₁ x (M \ J, I))) =
            ∑ J ∈ M.powerset, ((divPow Lvec (p ^ k)) ^ (p - 1)).coeff J *
              ((reorderSign I : L') * TowerMod.iota g₁ x (M \ J, I)) :=
          Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        rw [h1', h1]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        rw [TowerMod.iota_apply, ExtMod.iota_apply]
        by_cases h0 : (0 : Fin 1) ∉ I1
        · have hg1I : g₁ ∉ I := fun h => h0 (hg1_mem.mp h)
          rw [ite_eq_left hg1I, ite_eq_left h0, hsign_0, Int.cast_one, one_mul]
          change ((divPow vS (p ^ k)) ^ (p - 1)).coeff J1 *
              ((reorderSign I : L') * ((TowerMod.extSign g₁ I : L') * x (joinM (M1 \ J1, M2), insert g₁ I))) =
            ((divPow vS (p ^ k)) ^ (p - 1)).coeff J1 *
              ((reorderSign (joinI (insert 0 I1, I2, I3)) : L') *
                x (joinM (M1 \ J1, M2), joinI (insert 0 I1, I2, I3)))
          rw [← mul_assoc (reorderSign I : L'), hsign_g1_insert hg1I, hg1_insert]
        · have hg1m : ¬ g₁ ∉ I := fun h => h0 (fun h0' => h (hg1_mem.mpr h0'))
          rw [ite_eq_right hg1m, ite_eq_right h0]
          ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₃ _ => ?_
      let ef := outLayerEmb e₃
      have hef_mem : ef ∈ I ↔ e₃ ∈ I3 := by
        have hsp := congrArg (fun t => t.2.2) (towerSplitI_joinI hrk_pos bucket hb_g1 outLayerEmb hb_out (I1, I2, I3))
        change (Finset.univ.filter fun e : LayerIdx (k + 1) N_out => outLayerEmb e ∈ I) = I3 at hsp
        have := Finset.ext_iff.mp hsp e₃
        simpa [ef] using this
      have hef_erase : I.erase ef = joinI (I1, I2, I3.erase e₃) := by
        ext a
        simp only [I, joinI, towerJoinI, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hne, (h1 | h2) | ⟨e', he', rfl⟩⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · right; refine ⟨e', ⟨fun heq => hne (by subst heq; rfl), he'⟩, rfl⟩
        · rintro ((h1 | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
          · refine ⟨?_, Or.inl (Or.inl h1)⟩
            split_ifs at h1 with h0
            · intro heq
              have heq' : ef = g₁ := heq.symm.trans (Finset.mem_singleton.mp h1)
              have hbuck := hb_out e₃
              rw [show outLayerEmb e₃ = ef from rfl, heq', hb_g1] at hbuck
              exact absurd hbuck (by decide)
            · simp at h1
          · exact ⟨fun heq => by
              have hbuck := e'.2; rw [heq, hb_out e₃] at hbuck; exact absurd hbuck (by decide),
              Or.inl (Or.inr ⟨e', he', rfl⟩)⟩
          · exact ⟨fun heq => he'.1 (outLayerEmb.injective heq), Or.inr ⟨e', he'.2, rfl⟩⟩
      have hsign_ef_erase : ef ∈ I →
          (reorderSign I : L') * (TowerMod.extSign ef I : L') =
            (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
              (TowerMod.extSign e₃ I3 : L') * (reorderSign (I.erase ef) : L') := by
        intro hef
        have hmul := invCount_erase_mul bucket hef
        have hbuck_ef : bucket ef = 2 := hb_out e₃
        have hf1 : (I.erase ef).filter (fun y => bucket y < bucket ef) =
            (if (0 : Fin 1) ∈ I1 then {g₁} else ∅) ∪ I2.image (fun e => e.1) := by
          rw [hef_erase]
          dsimp only [joinI, towerJoinI]
          ext y
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hbuck_ef]
          constructor
          · rintro ⟨(h1 | h2) | ⟨e', _, rfl⟩, hlt⟩
            · exact Or.inl h1
            · exact Or.inr h2
            · have hb := hb_out e'; rw [hb] at hlt; exact absurd hlt (by decide)
          · rintro (h1 | ⟨e', he', rfl⟩)
            · refine ⟨Or.inl (Or.inl h1), ?_⟩
              split_ifs at h1 with h0
              · rw [Finset.mem_singleton.mp h1, hb_g1]; decide
              · simp at h1
            · refine ⟨Or.inl (Or.inr ⟨e', he', rfl⟩), ?_⟩
              rw [e'.2]; decide
        have hf2 : (I.erase ef).filter (fun x => bucket x = bucket ef ∧ x < ef) =
            (I3.filter (· < e₃)).image (fun e => outLayerEmb e) := by
          rw [hef_erase]
          dsimp only [joinI, towerJoinI]
          ext x
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hbuck_ef]
          constructor
          · rintro ⟨(h1 | ⟨e', _, rfl⟩) | ⟨e', he', rfl⟩, hbeq, hlt⟩
            · split_ifs at h1 with h0
              · rw [Finset.mem_singleton.mp h1, hb_g1] at hbeq; exact absurd hbeq (by decide)
              · simp at h1
            · have hbuck := e'.2; rw [hbeq] at hbuck; exact absurd hbuck (by decide)
            · have hlt' : e' < e₃ := (outLayerEmb.lt_iff_lt).mp hlt
              exact ⟨e', ⟨(Finset.mem_erase.mp he').2, hlt'⟩, rfl⟩
          · rintro ⟨e', ⟨he', hlt'⟩, rfl⟩
            have hne' : e' ≠ e₃ := ne_of_lt hlt'
            exact ⟨Or.inr ⟨e', Finset.mem_erase.mpr ⟨hne', he'⟩, rfl⟩, hb_out e',
              (outLayerEmb.lt_iff_lt).mpr hlt'⟩
        have ⟨_, hd2⟩ := towerJoinI_disj hrk_pos bucket hb_g1 outLayerEmb hb_out I1 I2 I3
        have hf1_card : ((I.erase ef).filter (fun y => bucket y < bucket ef)).card = I1.card + I2.card := by
          rw [hf1, Finset.card_union_of_disjoint hd2,
            Finset.card_image_of_injective _ Subtype.coe_injective]
          congr 1
          by_cases h0 : (0 : Fin 1) ∈ I1
          · have hI1 : I1 = {0} := by ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
            rw [ite_eq_left h0, hI1]; simp
          · have hI1 : I1 = ∅ := by ext a; have := Subsingleton.elim a 0; subst this; simp [h0]
            rw [ite_eq_right h0, hI1]; simp
        have hf2_card : ((I.erase ef).filter (fun x => bucket x = bucket ef ∧ x < ef)).card =
            (I3.filter (· < e₃)).card := by
          rw [hf2, Finset.card_image_of_injective _ outLayerEmb.injective]
        rw [hf1_card, hf2_card] at hmul
        have hmulL : (TowerMod.extSign ef I : L') * (reorderSign I : L') * (reorderSign (I.erase ef) : L') =
            (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
              (TowerMod.extSign e₃ I3 : L') := by
          have hm := congrArg (Int.cast : ℤ → L') hmul
          have hpowL : (((-1 : ℤ) ^ (I1.card + I2.card + (I3.filter (· < e₃)).card) : ℤ) : L') =
              (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
                (TowerMod.extSign e₃ I3 : L') := by
            push_cast
            rw [pow_add, pow_add, hbSign_pow_neg_one L' I1.card, hbSign_pow_neg_one L' I2.card]
            simp [TowerMod.extSign]
          simpa [TowerMod.extSign, reorderSign, invCount, Int.cast_pow, Int.cast_neg, Int.cast_one] using
            hm.trans hpowL
        have hsq : (reorderSign (I.erase ef) : L') * (reorderSign (I.erase ef) : L') = 1 := by
          dsimp only [reorderSign]; rw [← Int.cast_mul, ← pow_add, ← two_mul]; norm_cast; simp [pow_mul]
        calc (reorderSign I : L') * (TowerMod.extSign ef I : L')
            = (reorderSign I : L') * (TowerMod.extSign ef I : L') *
                ((reorderSign (I.erase ef) : L') * (reorderSign (I.erase ef) : L')) := by rw [hsq, mul_one]
          _ = ((TowerMod.extSign ef I : L') * (reorderSign I : L') * (reorderSign (I.erase ef) : L')) *
                (reorderSign (I.erase ef) : L') := by ring
          _ = (bSign (decide (I1.card % 2 = 1)) : L') * (bSign (decide (I2.card % 2 = 1)) : L') *
                (TowerMod.extSign e₃ I3 : L') * (reorderSign (I.erase ef) : L') := by rw [hmulL]
      rw [TowerMod.mulA_apply, TowerMod.mulA_apply, Finset.mul_sum, Finset.mul_sum]
      let idx_f := (⟨(outLayerEmb e₃).2.1,
        Nat.lt_of_lt_of_le (outLayerEmb e₃).2.2 (hN (Fin.zero_le (outLayerEmb e₃).1))⟩ : Fin (N 0))
      let idx_3 := (⟨e₃.2.1, Nat.lt_of_lt_of_le e₃.2.2 (hN_out (Fin.zero_le e₃.1))⟩ : Fin (N_out 0))
      have hv_in_S : ∀ a ∈ S, v_out idx_f a = 0 := fun a ha => by simp [v_out, ha]
      have hu_match : ∀ j : Fin m', u_out idx_3 j = v_out idx_f (eI j).1 := fun j => by
        have hidxf : idx_f = outEmb idx_3 := by
          ext; rfl
        have heq := congrFun (hu_out_eq idx_3) j
        change u_out idx_3 j = v' (outEmb idx_3) (eI j).1 at heq
        rw [heq, hidxf]
        simp [v_out, (eI j).2]
      have hlayer_eq : ((outLayerEmb e₃).1 : ℕ) = (e₃.1 : ℕ) := rfl
      have h1 := tower_divPow_out_split_coeff S eS eI (v_out idx_f) (p ^ (e₃.1 : ℕ)) hv_in_S
        (u_out idx_3) hu_match M1 M2 (fun M' => (reorderSign I : L') * TowerMod.eps ef x (M', I))
      have h1_swap : (∑ J ∈ M.powerset, (reorderSign I : L') *
          ((divPow (v_out idx_f) (p ^ (e₃.1 : ℕ))).coeff J * TowerMod.eps ef x (M \ J, I))) =
          ∑ J ∈ M.powerset, (divPow (v_out idx_f) (p ^ (e₃.1 : ℕ))).coeff J *
            ((reorderSign I : L') * TowerMod.eps ef x (M \ J, I)) :=
        Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [hlayer_eq, h1_swap, h1]
      refine Finset.sum_congr rfl fun J2 _ => ?_
      rw [TowerMod.eps_apply, TowerMod.eps_apply]
      by_cases he3 : e₃ ∈ I3
      · have hefI : ef ∈ I := hef_mem.mpr he3
        rw [ite_eq_left hefI, ite_eq_left he3]
        have hTeq_val : ∀ M' I', T_eq x ((M1, I1), I2, M', I') =
            (reorderSign (joinI (I1, I2, I')) : L') * x (joinM (M1, M'), joinI (I1, I2, I')) :=
          fun _ _ => rfl
        have hsub_I3 : @Finset.erase (LayerIdx (k + 1) N_out) (fun a b => Sigma.instDecidableEqSigma a b) I3 e₃ =
            I3.erase e₃ :=
          congrArg (fun d => @Finset.erase _ d I3 e₃) (Subsingleton.elim _ _)
        rw [hTeq_val, hsub_I3, ← mul_assoc (reorderSign I : L'), hsign_ef_erase hefI, hef_erase]
        dsimp only [joinM, idx_3]
        ring
      · have hnef : ef ∉ I := mt hef_mem.mp he3
        rw [ite_eq_right hnef, ite_eq_right he3]
        ring
  have hC1_van : ∀ h' < (S.card : ℤ) + 1 - (p ^ k : ℤ), C_one.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ := dp_string_lemma hp vS hvS h' hh' x
      (fun M₁ I₁ hne => hx_wt (M₁, I₁) hne) hx_cyc
    exact ⟨y, fun ⟨M₁, I₁⟩ hne => hy_wt M₁ I₁ hne, hy_eq⟩
  have hC2_van : ∀ h' < (0 : ℤ), C_mid.Vanishes h' := fun h' hh' x hx_wt _ => by
    refine ⟨0, fun _ _ => rfl, ?_⟩
    ext I₂
    symm
    apply hx_wt I₂
    have hnn : 0 ≤ ∑ e ∈ I₂, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1.1 : ℕ) : ℤ)) :=
      Finset.sum_nonneg fun e _ => towerWeight_term_nonneg hp.two_le e.1
    change ∑ e ∈ I₂, ((p ^ (k + 1) : ℤ) - 2 * (p ^ (e.1.1 : ℕ) : ℤ)) ≠ h'
    omega
  have hC3_van : ∀ h' < b', C_zero.Vanishes h' := fun h' hh' x hx_wt hx_cyc => by
    obtain ⟨y, hy_wt, hy_eq⟩ := hC0 h' hh' x ⟨fun M₂ I₃ hne => hx_wt (M₂, I₃) hne, hx_cyc⟩
    exact ⟨y, fun ⟨M₂, I₃⟩ hne => hy_wt M₂ I₃ hne, hy_eq⟩
  have hC23_van : ∀ h' < (0 : ℤ) + b', (tensorComp C_mid C_zero).Vanishes h' :=
    tensorComp_vanishes C_mid C_zero 0 b' hC2_van hC3_van
  have hCtot_van : ∀ h' < ((S.card : ℤ) + 1 - (p ^ k : ℤ)) + ((0 : ℤ) + b'), C_tot.Vanishes h' :=
    tensorComp_vanishes C_one (tensorComp C_mid C_zero)
      ((S.card : ℤ) + 1 - (p ^ k : ℤ)) (0 + b') hC1_van hC23_van
  intro h hh x ⟨hx_wt, hx_cyc⟩
  have hTx_wt : ∀ t, C_tot.wt t ≠ h → T_eq x t = 0 := by
    intro t ht
    change (reorderSign (idxEquiv.symm t).2 : L') * x (idxEquiv.symm t) = 0
    rw [hx_wt (idxEquiv.symm t).1 (idxEquiv.symm t).2 (by
      rw [← hwt_idx (idxEquiv.symm t), idxEquiv.apply_symm_apply]; exact ht), mul_zero]
  have hTx_cyc : C_tot.d (T_eq x) = 0 := by
    rw [← hTeq_conj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hCtot_van h (by omega) (T_eq x) hTx_wt hTx_cyc
  refine ⟨T_eq.symm y, ?_, ?_⟩
  · intro M I hne
    change (reorderSign I : L') * y (idxEquiv (M, I)) = 0
    rw [hy_wt (idxEquiv (M, I)) (by rw [hwt_idx (M, I)]; exact hne), mul_zero]
  · apply T_eq.injective
    rw [hTeq_conj, T_eq.apply_symm_apply, hy_eq]

/-- Filtration degree `φ` on `(M, I)` for climbing from `tD0` to `D_std`. -/
def tFilDeg (p : ℕ) {k m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (bucket : LayerIdx (k + 1) N → Fin 3)
    (M : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) : ℕ :=
  (I.filter fun e => bucket e = 1).card +
    (∑ e ∈ I.filter fun e => bucket e = 2, p ^ (e.1 : ℕ)) +
    ((Finset.univ \ S) \ M).card

private def tFilProj (p : ℕ) {k m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (bucket : LayerIdx (k + 1) N → Fin 3) (f : ℕ) :
    TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N where
  toFun x q := if tFilDeg p S bucket q.1 q.2 = f then x q else 0
  map_add' x y := by ext q; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] private lemma tFilProj_apply (p : ℕ) {k m : ℕ} {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (bucket : LayerIdx (k + 1) N → Fin 3) (f : ℕ)
    (x : TowerMod L' m (k + 1) N) (M : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    tFilProj (L' := L') p S bucket f x (M, I) =
      if tFilDeg p S bucket M I = f then x (M, I) else 0 := rfl

private lemma tFilDeg_le {p k m : ℕ} (hp : 1 ≤ p) {N : Fin (k + 1) → ℕ}
    (S : Finset (Fin m)) (bucket : LayerIdx (k + 1) N → Fin 3)
    (M : Finset (Fin m)) (I : Finset (LayerIdx (k + 1) N)) :
    tFilDeg p S bucket M I ≤ Fintype.card (LayerIdx (k + 1) N) * (1 + p ^ k) + m := by
  unfold tFilDeg
  have h1 : (I.filter fun e => bucket e = 1).card ≤ Fintype.card (LayerIdx (k + 1) N) :=
    Finset.card_le_univ _
  have h2 : (∑ e ∈ I.filter fun e => bucket e = 2, p ^ (e.1 : ℕ)) ≤
      Fintype.card (LayerIdx (k + 1) N) * p ^ k := by
    calc (∑ e ∈ I.filter fun e => bucket e = 2, p ^ (e.1 : ℕ))
        ≤ ∑ _e ∈ I.filter fun e => bucket e = 2, p ^ k :=
          Finset.sum_le_sum fun e _ =>
            Nat.pow_le_pow_right hp (Nat.le_of_lt_succ e.1.isLt)
      _ = (I.filter fun e => bucket e = 2).card * p ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card (LayerIdx (k + 1) N) * p ^ k :=
          Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have h3 : ((Finset.univ \ S) \ M).card ≤ m :=
    (Finset.card_le_univ _).trans (by simp)
  nlinarith

private lemma out_sdiff_sdiff_of_sub {m : ℕ} (S M J : Finset (Fin m)) (hJM : J ⊆ M) :
    ((Finset.univ \ S) \ (M \ J)).card = ((Finset.univ \ S) \ M).card + (J \ S).card := by
  have hunion : (Finset.univ \ S) \ (M \ J) = ((Finset.univ \ S) \ M) ∪ (J \ S) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨haS, haMJ⟩
      by_cases haM : a ∈ M
      · right; exact ⟨by_contra fun haJ => haMJ ⟨haM, haJ⟩, haS⟩
      · left; exact ⟨haS, haM⟩
    · rintro (⟨haS, haM⟩ | ⟨haJ, haS⟩)
      · exact ⟨haS, fun ⟨hM, _⟩ => haM hM⟩
      · exact ⟨haS, fun ⟨_, hJ⟩ => hJ haJ⟩
  have hdisj : Disjoint ((Finset.univ \ S) \ M) (J \ S) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha1).2 (hJM (Finset.mem_sdiff.mp ha2).1)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma mulA_sum_left {R : Type*} [CommRing R] {m k : ℕ} {N : Fin (k + 1) → ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → SqZeroAlg R m) (x : TowerMod R m (k + 1) N) :
    TowerMod.mulA (∑ i ∈ s, f i) x = ∑ i ∈ s, TowerMod.mulA (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TowerMod.mulA_zero_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, TowerMod.mulA_add_left, ih, Finset.sum_insert ha]

private lemma sqZeroAlg_supp_divPow {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m))
    (u : Fin m → R) (hu : ∀ a, a ∉ S → u a = 0) (d : ℕ) :
    ∀ J : Finset (Fin m), (divPow u d).coeff J ≠ 0 → J ⊆ S := by
  intro J hJ a ha
  by_contra haS
  apply hJ
  rw [divPow_coeff]
  split_ifs
  · exact Finset.prod_eq_zero ha (hu a haS)
  · rfl

private lemma sqZeroAlg_supp_mul {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m))
    (a b : SqZeroAlg R m)
    (ha : ∀ J, a.coeff J ≠ 0 → J ⊆ S) (hb : ∀ J, b.coeff J ≠ 0 → J ⊆ S) :
    ∀ J : Finset (Fin m), (a * b).coeff J ≠ 0 → J ⊆ S := by
  intro J hJ
  rw [SqZeroAlg.mul_coeff] at hJ
  by_contra hnot
  apply hJ
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hiS : i ⊆ S
  · have hJi : ¬ (J \ i ⊆ S) := fun hsub => hnot fun x hx =>
      if hxi : x ∈ i then hiS hxi else hsub (Finset.mem_sdiff.mpr ⟨hx, hxi⟩)
    have hb0 : b.coeff (J \ i) = 0 := by_contra fun hne => hJi (hb _ hne)
    rw [hb0, mul_zero]
  · have ha0 : a.coeff i = 0 := by_contra fun hne => hiS (ha _ hne)
    rw [ha0, zero_mul]

private lemma sqZeroAlg_supp_pow {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m))
    (a : SqZeroAlg R m) (ha : ∀ J, a.coeff J ≠ 0 → J ⊆ S) (n : ℕ) :
    ∀ J : Finset (Fin m), (a ^ n).coeff J ≠ 0 → J ⊆ S := by
  induction n with
  | zero =>
    intro J hJ
    rw [pow_zero, SqZeroAlg.one_coeff] at hJ
    split_ifs at hJ with h0
    · subst h0; exact Finset.empty_subset S
    · exact absurd rfl hJ
  | succ n ih =>
    rw [pow_succ]
    exact sqZeroAlg_supp_mul S (a ^ n) a ih ha

private lemma divPow_out_coeff_props {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m))
    (vout : Fin m → R) (hvout : ∀ a ∈ S, vout a = 0) (d : ℕ) (J : Finset (Fin m))
    (hJ : (divPow vout d).coeff J ≠ 0) :
    (J \ S).card = d := by
  have hcard : J.card = d := by
    by_contra hne
    apply hJ
    rw [divPow_coeff, ite_eq_right hne]
  have hsub : J \ S = J := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro x hx hxS
    apply hJ
    rw [divPow_coeff, ite_eq_left hcard]
    exact Finset.prod_eq_zero hx (hvout x hxS)
  rw [hsub, hcard]

private lemma divPow_in_out_sdiff_lt {R : Type*} [CommRing R] {m : ℕ} (S : Finset (Fin m))
    (vin vout : Fin m → R) (hvin : ∀ a, a ∉ S → vin a = 0)
    {a d : ℕ} (ha1 : 1 ≤ a) (had : a ≤ d) (J : Finset (Fin m))
    (hJ : (divPow vin a * divPow vout (d - a)).coeff J ≠ 0) :
    (J \ S).card < d := by
  rw [SqZeroAlg.mul_coeff] at hJ
  obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  have ha0 : (divPow vin a).coeff i ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have hb0 : (divPow vout (d - a)).coeff (J \ i) ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have hiS : i ⊆ S := sqZeroAlg_supp_divPow S vin hvin a i ha0
  have hJi_card : (J \ i).card = d - a := by
    by_contra hne_c
    apply hb0
    rw [divPow_coeff, ite_eq_right hne_c]
  have hsub : J \ S ⊆ J \ i := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hxi => (Finset.mem_sdiff.mp hx).2 (hiS hxi)⟩
  calc (J \ S).card ≤ (J \ i).card := Finset.card_le_card hsub
    _ = d - a := hJi_card
    _ < d := by omega

private lemma tFil_climb_step_vanishes {p k m : ℕ} {N : Fin (k + 1) → ℕ} (hp : p.Prime)
    (hN : Antitone N) (hrk_pos : 0 < N (Fin.last k))
    (S : Finset (Fin m)) (v' : Fin (N 0) → Fin m → L') (isIn : Fin (N 0) → Bool)
    (hS_supp : ∀ a : Fin m, a ∈ S ↔
      v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ a ≠ 0)
    (his0 : isIn ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ = true)
    (hv_supp : ∀ i : Fin (N 0), isIn i = true → ∀ a, a ∉ S → v' i a = 0)
    {h : ℤ} :
    let g₁ : LayerIdx (k + 1) N := ⟨Fin.last k, ⟨0, hrk_pos⟩⟩
    let isInE : LayerIdx (k + 1) N → Bool := fun e =>
      isIn ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩
    let v_out : Fin (N 0) → Fin m → L' := fun i a => if a ∈ S then 0 else v' i a
    let tD0 : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
      (TowerMod.mulALin (divPow (v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ∘ₗ
          TowerMod.eps g₁ +
        TowerMod.mulALin ((divPow (v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1)) ∘ₗ
          TowerMod.iota g₁) +
      ∑ e : LayerIdx (k + 1) N,
        if isInE e = false then
          TowerMod.mulALin (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))) ∘ₗ
            TowerMod.eps e
        else 0
    let D_std := towerDiff p k hN v' (fun i => if i = ⟨0, hrk_pos⟩ then 1 else 0)
    (∀ y, D_std (D_std y) = 0) →
    (∀ h' y, IsTWeight p k h' y → IsTWeight p k (h' + (p ^ (k + 1) : ℤ)) (D_std y)) →
    TCohomVanishes p k tD0 h →
    TCohomVanishes p k D_std h := by
  intro g₁ isInE v_out tD0 D_std hD_sq hD_wt htD0_van
  let Lvec : Fin m → L' := v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩
  let v_in : Fin (N 0) → Fin m → L' := fun i a => if a ∈ S then v' i a else 0
  let bucket : LayerIdx (k + 1) N → Fin 3 := fun e =>
    if e = g₁ then 0 else if isInE e = true then 1 else 2
  have hv_split : ∀ i : Fin (N 0), v' i = v_in i + v_out i := fun i => by
    ext a; simp only [Pi.add_apply, v_in, v_out]; split_ifs <;> simp
  let tDpos : TowerMod L' m (k + 1) N →ₗ[L'] TowerMod L' m (k + 1) N :=
    (∑ e : LayerIdx (k + 1) N,
      if bucket e = 1 then
        TowerMod.mulALin (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
          (p ^ (e.1 : ℕ))) ∘ₗ TowerMod.eps e
      else 0) +
    ∑ e : LayerIdx (k + 1) N,
      if bucket e = 2 then
        ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
          TowerMod.mulALin
            (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
              divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
                (p ^ (e.1 : ℕ) - a)) ∘ₗ TowerMod.eps e
      else 0
  have hD_split : D_std = tD0 + tDpos := by
    refine LinearMap.ext fun x => ?_
    dsimp only [D_std, tD0, tDpos]
    rw [towerDiff_apply]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      TowerMod.mulALin_apply]
    have h_iota : (∑ i : Fin (N (Fin.last k)),
        (if i = ⟨0, hrk_pos⟩ then (1 : L') else 0) •
          TowerMod.mulA
            ((divPow (v' ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩) (p ^ k)) ^ (p - 1))
            (TowerMod.iota ⟨Fin.last k, i⟩ x)) =
        TowerMod.mulA ((divPow Lvec (p ^ k)) ^ (p - 1)) (TowerMod.iota g₁ x) := by
      rw [Finset.sum_eq_single ⟨0, hrk_pos⟩]
      · simp [Lvec, g₁]
      · intro i _ hi; rw [ite_eq_right hi, zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h_eps : ∀ e : LayerIdx (k + 1) N,
        TowerMod.mulA
          (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
          (TowerMod.eps e x) =
        (if e = g₁ then TowerMod.mulA (divPow Lvec (p ^ k)) (TowerMod.eps g₁ x) else 0) +
        (if isInE e = false then
          TowerMod.mulA (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
            (TowerMod.eps e x) else 0) +
        (if bucket e = 1 then
          TowerMod.mulA (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
            (TowerMod.eps e x) else 0) +
        (if bucket e = 2 then
          ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
            TowerMod.mulA
              (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
                divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
                  (p ^ (e.1 : ℕ) - a))
              (TowerMod.eps e x) else 0) := by
      intro e
      let idx := (⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩ : Fin (N 0))
      by_cases hg : e = g₁
      · subst hg
        have his : isInE g₁ = true := his0
        have hfalse : isInE g₁ ≠ false := by simp [his]
        have hb1 : bucket g₁ ≠ 1 := by simp [bucket]
        have hb2 : bucket g₁ ≠ 2 := by simp [bucket]
        rw [ite_eq_left rfl, ite_eq_right hfalse, ite_eq_right hb1, ite_eq_right hb2]
        simp [Lvec, g₁, Fin.val_last]
      · by_cases ht : isInE e = true
        · have hfalse : isInE e ≠ false := by simp [ht]
          have hb1 : bucket e = 1 := by simp [bucket, hg, ht]
          have hb2 : bucket e ≠ 2 := by simp [hb1]
          rw [ite_eq_right hg, ite_eq_right hfalse, ite_eq_left hb1, ite_eq_right hb2]
          ring
        · have hf : isInE e = false := by cases h' : isInE e <;> simp_all
          have hb1 : bucket e ≠ 1 := by simp [bucket, hg, hf]
          have hb2 : bucket e = 2 := by simp [bucket, hg, hf]
          rw [ite_eq_right hg, ite_eq_left hf, ite_eq_right hb1, ite_eq_left hb2]
          have hadd : divPow (v' idx) (p ^ (e.1 : ℕ)) =
              divPow (v_out idx) (p ^ (e.1 : ℕ)) +
              ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
                divPow (v_in idx) a * divPow (v_out idx) (p ^ (e.1 : ℕ) - a) := by
            rw [hv_split idx, divPow_add, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
            simp only [divPow_zero, one_mul, tsub_zero]
            have hico : Finset.Ico 1 (p ^ (e.1 : ℕ) + 1) = Finset.Icc 1 (p ^ (e.1 : ℕ)) := by
              ext a; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
            rw [hico]
          rw [hadd, TowerMod.mulA_add_left, mulA_sum_left]
          abel
    have hsum_eps : (∑ e : LayerIdx (k + 1) N,
        TowerMod.mulA
          (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
          (TowerMod.eps e x)) =
        TowerMod.mulA (divPow Lvec (p ^ k)) (TowerMod.eps g₁ x) +
        (∑ e : LayerIdx (k + 1) N, if isInE e = false then
          TowerMod.mulA (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
            (TowerMod.eps e x) else 0) +
        ((∑ e : LayerIdx (k + 1) N, if bucket e = 1 then
          TowerMod.mulA (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
            (TowerMod.eps e x) else 0) +
        ∑ e : LayerIdx (k + 1) N, if bucket e = 2 then
          ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
            TowerMod.mulA
              (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
                divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
                  (p ^ (e.1 : ℕ) - a))
              (TowerMod.eps e x) else 0) := by
      rw [Finset.sum_congr rfl fun e _ => h_eps e]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ g₁]
      simp only [Finset.mem_univ, ite_true]
      abel
    have hs1 : (∑ e : LayerIdx (k + 1) N, (if isInE e = false then
        TowerMod.mulALin (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))) ∘ₗ
          TowerMod.eps e else 0) x) =
        ∑ e : LayerIdx (k + 1) N, if isInE e = false then
          TowerMod.mulA (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
            (TowerMod.eps e x) else 0 := by
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
    have hs2 : (∑ e : LayerIdx (k + 1) N, (if bucket e = 1 then
        TowerMod.mulALin (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))) ∘ₗ
          TowerMod.eps e else 0) x) =
        ∑ e : LayerIdx (k + 1) N, if bucket e = 1 then
          TowerMod.mulA (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
            (TowerMod.eps e x) else 0 := by
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
    have hs3 : (∑ e : LayerIdx (k + 1) N, (if bucket e = 2 then
        ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
          TowerMod.mulALin (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
            divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ) - a)) ∘ₗ
            TowerMod.eps e else 0) x) =
        ∑ e : LayerIdx (k + 1) N, if bucket e = 2 then
          ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
            TowerMod.mulA (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
              divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ) - a))
              (TowerMod.eps e x) else 0 := by
      refine Finset.sum_congr rfl fun e _ => by
        split_ifs
        · simp [LinearMap.sum_apply]
        · rfl
    rw [h_iota, hsum_eps, hs1, hs2, hs3]
    abel
  have hLvec_zero : ∀ a, a ∉ S → Lvec a = 0 := fun a ha => by
    by_contra hne; exact ha ((hS_supp a).mpr hne)
  have hv_in_zero : ∀ i a, a ∉ S → v_in i a = 0 := fun i a ha => by simp [v_in, ha]
  have hv_out_zero : ∀ i a, a ∈ S → v_out i a = 0 := fun i a ha => by simp [v_out, ha]
  have htFil_wt : ∀ (f : ℕ) (h' : ℤ) (y : TowerMod L' m (k + 1) N),
      IsTWeight p k h' y → IsTWeight p k h' (tFilProj (L' := L') p S bucket f y) := by
    intro f h' y hy M I hne
    simp only [tFilProj_apply]
    split_ifs
    · exact hy M I hne
    · rfl
  have hdeg_g1_erase : ∀ {M J : Finset (Fin m)} {I : Finset (LayerIdx (k + 1) N)},
      J ⊆ M → J ⊆ S → g₁ ∈ I →
      tFilDeg p S bucket (M \ J) (I.erase g₁) = tFilDeg p S bucket M I := by
    intro M J I hJM hJS hgI
    unfold tFilDeg
    have h1 : ((I.erase g₁).filter fun e => bucket e = 1) = I.filter fun e => bucket e = 1 := by
      ext e; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, heI⟩, hb⟩ => ⟨heI, hb⟩, fun ⟨heI, hb⟩ => ⟨⟨?_, heI⟩, hb⟩⟩
      intro heq; subst heq; simp [bucket] at hb
    have h2 : ((I.erase g₁).filter fun e => bucket e = 2) = I.filter fun e => bucket e = 2 := by
      ext e; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, heI⟩, hb⟩ => ⟨heI, hb⟩, fun ⟨heI, hb⟩ => ⟨⟨?_, heI⟩, hb⟩⟩
      intro heq; subst heq; simp [bucket] at hb
    have h3 : (J \ S).card = 0 := by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hJS, Finset.card_empty]
    rw [h1, h2, out_sdiff_sdiff_of_sub S M J hJM, h3, add_zero]
  have hdeg_g1_insert : ∀ {M J : Finset (Fin m)} {I : Finset (LayerIdx (k + 1) N)},
      J ⊆ M → J ⊆ S → g₁ ∉ I →
      tFilDeg p S bucket (M \ J) (insert g₁ I) = tFilDeg p S bucket M I := by
    intro M J I hJM hJS hgI
    unfold tFilDeg
    have h1 : ((insert g₁ I).filter fun e => bucket e = 1) = I.filter fun e => bucket e = 1 := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨h, hb⟩ => ⟨h.resolve_left ?_, hb⟩, fun ⟨heI, hb⟩ => ⟨Or.inr heI, hb⟩⟩
      intro heq; subst heq; simp [bucket] at hb
    have h2 : ((insert g₁ I).filter fun e => bucket e = 2) = I.filter fun e => bucket e = 2 := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨h, hb⟩ => ⟨h.resolve_left ?_, hb⟩, fun ⟨heI, hb⟩ => ⟨Or.inr heI, hb⟩⟩
      intro heq; subst heq; simp [bucket] at hb
    have h3 : (J \ S).card = 0 := by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hJS, Finset.card_empty]
    rw [h1, h2, out_sdiff_sdiff_of_sub S M J hJM, h3, add_zero]
  have hdeg_out_erase : ∀ {M J : Finset (Fin m)} {I : Finset (LayerIdx (k + 1) N)}
      {e : LayerIdx (k + 1) N},
      J ⊆ M → bucket e = 2 → e ∈ I → (J \ S).card = p ^ (e.1 : ℕ) →
      tFilDeg p S bucket (M \ J) (I.erase e) = tFilDeg p S bucket M I := by
    intro M J I e hJM hbe heI hJcard
    unfold tFilDeg
    have h1 : ((I.erase e).filter fun e' => bucket e' = 1) = I.filter fun e' => bucket e' = 1 := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hI⟩, hb⟩ => ⟨hI, hb⟩, fun ⟨hI, hb⟩ => ⟨⟨?_, hI⟩, hb⟩⟩
      intro heq; subst heq; rw [hbe] at hb; cases hb
    have h2 : (I.filter fun e' => bucket e' = 2) =
        insert e ((I.erase e).filter fun e' => bucket e' = 2) := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨he'I, hb⟩
        by_cases heq : e' = e
        · exact Or.inl heq
        · exact Or.inr ⟨⟨heq, he'I⟩, hb⟩
      · rintro (rfl | ⟨⟨_, he'I⟩, hb⟩)
        · exact ⟨heI, hbe⟩
        · exact ⟨he'I, hb⟩
    have hnot : e ∉ ((I.erase e).filter fun e' => bucket e' = 2) := by simp
    have hsum : (∑ e' ∈ I.filter fun e' => bucket e' = 2, p ^ (e'.1 : ℕ)) =
        p ^ (e.1 : ℕ) + ∑ e' ∈ (I.erase e).filter fun e' => bucket e' = 2, p ^ (e'.1 : ℕ) := by
      rw [h2, Finset.sum_insert hnot]
    rw [h1, hsum, out_sdiff_sdiff_of_sub S M J hJM, hJcard]
    omega
  have htD0_fil : ∀ f y, tFilProj p S bucket f (tD0 y) = tD0 (tFilProj p S bucket f y) := by
    intro f y
    ext ⟨M, I⟩
    dsimp only [tD0]
    simp only [tFilProj_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      TowerMod.mulALin_apply]
    have hterm1 : (if tFilDeg p S bucket M I = f then
          TowerMod.mulA (divPow Lvec (p ^ k)) (TowerMod.eps g₁ y) (M, I) else 0) =
        TowerMod.mulA (divPow Lvec (p ^ k)) (TowerMod.eps g₁ (tFilProj p S bucket f y)) (M, I) := by
      rw [TowerMod.mulA_apply, TowerMod.mulA_apply]
      by_cases hf : tFilDeg p S bucket M I = f
      · rw [ite_eq_left hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [TowerMod.eps_apply, TowerMod.eps_apply]
        split_ifs with hg
        · by_cases hJ0 : (divPow Lvec (p ^ k)).coeff J = 0
          · rw [hJ0, zero_mul, zero_mul]
          · have hJS := sqZeroAlg_supp_divPow S Lvec hLvec_zero (p ^ k) J hJ0
            rw [tFilProj_apply, ite_eq_left ((hdeg_g1_erase (Finset.mem_powerset.mp hJ) hJS hg).trans hf)]
        · simp
      · rw [ite_eq_right hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [TowerMod.eps_apply]
        split_ifs with hg
        · by_cases hJ0 : (divPow Lvec (p ^ k)).coeff J = 0
          · rw [hJ0, zero_mul]
          · have hJS := sqZeroAlg_supp_divPow S Lvec hLvec_zero (p ^ k) J hJ0
            rw [tFilProj_apply, ite_eq_right (by rw [hdeg_g1_erase (Finset.mem_powerset.mp hJ) hJS hg]; exact hf),
              mul_zero, mul_zero]
        · simp
    have hterm2 : (if tFilDeg p S bucket M I = f then
          TowerMod.mulA ((divPow Lvec (p ^ k)) ^ (p - 1)) (TowerMod.iota g₁ y) (M, I) else 0) =
        TowerMod.mulA ((divPow Lvec (p ^ k)) ^ (p - 1)) (TowerMod.iota g₁ (tFilProj p S bucket f y)) (M, I) := by
      rw [TowerMod.mulA_apply, TowerMod.mulA_apply]
      by_cases hf : tFilDeg p S bucket M I = f
      · rw [ite_eq_left hf]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [TowerMod.iota_apply, TowerMod.iota_apply]
        by_cases hg : g₁ ∉ I
        · rw [ite_eq_left hg, ite_eq_left hg]
          by_cases hJ0 : ((divPow Lvec (p ^ k)) ^ (p - 1)).coeff J = 0
          · simp only [hJ0, zero_mul]
          · have hJS := sqZeroAlg_supp_pow S (divPow Lvec (p ^ k))
              (sqZeroAlg_supp_divPow S Lvec hLvec_zero (p ^ k)) (p - 1) J hJ0
            rw [tFilProj_apply, ite_eq_left ((hdeg_g1_insert (Finset.mem_powerset.mp hJ) hJS hg).trans hf)]
        · rw [ite_eq_right hg, ite_eq_right hg]
      · rw [ite_eq_right hf]
        symm
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [TowerMod.iota_apply]
        by_cases hg : g₁ ∉ I
        · rw [ite_eq_left hg]
          by_cases hJ0 : ((divPow Lvec (p ^ k)) ^ (p - 1)).coeff J = 0
          · simp only [hJ0, zero_mul]
          · have hJS := sqZeroAlg_supp_pow S (divPow Lvec (p ^ k))
              (sqZeroAlg_supp_divPow S Lvec hLvec_zero (p ^ k)) (p - 1) J hJ0
            rw [tFilProj_apply, ite_eq_right (by rw [hdeg_g1_insert (Finset.mem_powerset.mp hJ) hJS hg]; exact hf),
              mul_zero, mul_zero]
        · rw [ite_eq_right hg, mul_zero]
    have hterm3 : (if tFilDeg p S bucket M I = f then ∑ e : LayerIdx (k + 1) N,
          (if isInE e = false then
            TowerMod.mulALin (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))) ∘ₗ
              TowerMod.eps e else 0) y (M, I) else 0) =
        ∑ e : LayerIdx (k + 1) N,
          (if isInE e = false then
            TowerMod.mulALin (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))) ∘ₗ
              TowerMod.eps e else 0) (tFilProj p S bucket f y) (M, I) := by
      have hite : ∀ e : LayerIdx (k + 1) N,
          (if tFilDeg p S bucket M I = f then
            (if isInE e = false then
              TowerMod.mulA (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
                (TowerMod.eps e y) (M, I) else 0) else 0) =
          (if isInE e = false then
            TowerMod.mulA (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ)))
              (TowerMod.eps e (tFilProj p S bucket f y)) (M, I) else 0) := by
        intro e
        by_cases he : isInE e = false
        · have hne_g1 : e ≠ g₁ := by
            intro heq; subst heq
            have htrue : isInE g₁ = true := his0
            rw [htrue] at he; cases he
          have hbe : bucket e = 2 := by simp [bucket, hne_g1, he]
          rw [ite_eq_left he, ite_eq_left he]
          rw [TowerMod.mulA_apply, TowerMod.mulA_apply]
          by_cases hf : tFilDeg p S bucket M I = f
          · rw [ite_eq_left hf]
            refine Finset.sum_congr rfl fun J hJ => ?_
            rw [TowerMod.eps_apply, TowerMod.eps_apply]
            split_ifs with heI
            · by_cases hJ0 : (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))).coeff J = 0
              · rw [hJ0, zero_mul, zero_mul]
              · have hJc := divPow_out_coeff_props S _ (hv_out_zero _) (p ^ (e.1 : ℕ)) J hJ0
                rw [tFilProj_apply, ite_eq_left ((hdeg_out_erase (Finset.mem_powerset.mp hJ) hbe heI hJc).trans hf)]
            · simp
          · rw [ite_eq_right hf]
            symm
            refine Finset.sum_eq_zero fun J hJ => ?_
            rw [TowerMod.eps_apply]
            split_ifs with heI
            · by_cases hJ0 : (divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) (p ^ (e.1 : ℕ))).coeff J = 0
              · rw [hJ0, zero_mul]
              · have hJc := divPow_out_coeff_props S _ (hv_out_zero _) (p ^ (e.1 : ℕ)) J hJ0
                rw [tFilProj_apply, ite_eq_right (by rw [hdeg_out_erase (Finset.mem_powerset.mp hJ) hbe heI hJc]; exact hf),
                  mul_zero, mul_zero]
            · simp
        · simp [he]
      by_cases hf : tFilDeg p S bucket M I = f
      · rw [ite_eq_left hf]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with he
        · have this' := hite e
          rw [ite_eq_left hf, ite_eq_left he, ite_eq_left he] at this'
          simp only [LinearMap.comp_apply, TowerMod.mulALin_apply]
          exact this'
        · rfl
      · rw [ite_eq_right hf]
        symm
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with he
        · have this' := hite e
          rw [ite_eq_right hf, ite_eq_left he] at this'
          simp only [LinearMap.comp_apply, TowerMod.mulALin_apply]
          exact this'.symm
        · rfl
    split_ifs with hf
    · simp only [Pi.add_apply, Finset.sum_apply]
      have ht1 := hterm1; rw [ite_eq_left hf] at ht1
      have ht2 := hterm2; rw [ite_eq_left hf] at ht2
      have ht3 := hterm3; rw [ite_eq_left hf] at ht3
      dsimp only [Lvec] at ht1 ht2
      rw [ht1, ht2, ht3]
    · simp only [Pi.add_apply, Finset.sum_apply]
      have ht1 := hterm1; rw [ite_eq_right hf] at ht1
      have ht2 := hterm2; rw [ite_eq_right hf] at ht2
      have ht3 := hterm3; rw [ite_eq_right hf] at ht3
      dsimp only [Lvec] at ht1 ht2
      rw [← ht1, ← ht2, ← ht3, add_zero, add_zero]
  have htDpos_lt : ∀ y M I,
      (∀ M' I', tFilDeg p S bucket M' I' < tFilDeg p S bucket M I → y (M', I') = 0) →
      tDpos y (M, I) = 0 := by
    intro y M I hy
    dsimp only [tDpos]
    simp only [LinearMap.add_apply, LinearMap.sum_apply]
    have hz1 : (∑ e : LayerIdx (k + 1) N, (if bucket e = 1 then
        TowerMod.mulALin (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
          (p ^ (e.1 : ℕ))) ∘ₗ TowerMod.eps e else 0) y (M, I)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hb1
      · have he_true : isInE e = true := by
          dsimp only [bucket] at hb1
          split_ifs at hb1 with h1 h2
          · cases hb1
          · exact h2
          · cases hb1
        simp only [LinearMap.comp_apply, TowerMod.mulALin_apply]
        rw [TowerMod.mulA_apply]
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [TowerMod.eps_apply]
        split_ifs with heI
        · by_cases hJ0 : (divPow (v' ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
              (p ^ (e.1 : ℕ))).coeff J = 0
          · rw [hJ0, zero_mul]
          · have hJS : J ⊆ S := sqZeroAlg_supp_divPow S _ (hv_supp _ he_true) (p ^ (e.1 : ℕ)) J hJ0
            have hlt_deg : tFilDeg p S bucket (M \ J) (I.erase e) < tFilDeg p S bucket M I := by
              unfold tFilDeg
              have h1 : (I.filter fun e' => bucket e' = 1) =
                  insert e ((I.erase e).filter fun e' => bucket e' = 1) := by
                ext e'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · intro ⟨he'I, hb⟩
                  by_cases heq : e' = e
                  · exact Or.inl heq
                  · exact Or.inr ⟨⟨heq, he'I⟩, hb⟩
                · rintro (rfl | ⟨⟨_, he'I⟩, hb⟩)
                  · exact ⟨heI, hb1⟩
                  · exact ⟨he'I, hb⟩
              have hnot : e ∉ ((I.erase e).filter fun e' => bucket e' = 1) := by simp
              have hcard1 : (I.filter fun e' => bucket e' = 1).card =
                  ((I.erase e).filter fun e' => bucket e' = 1).card + 1 := by
                rw [h1, Finset.card_insert_of_notMem hnot]
              have h2 : ((I.erase e).filter fun e' => bucket e' = 2) = I.filter fun e' => bucket e' = 2 := by
                ext e'; simp only [Finset.mem_filter, Finset.mem_erase]
                refine ⟨fun ⟨⟨_, hI⟩, hb⟩ => ⟨hI, hb⟩, fun ⟨hI, hb⟩ => ⟨⟨?_, hI⟩, hb⟩⟩
                intro heq; subst heq; rw [hb1] at hb; cases hb
              have h3 : (J \ S).card = 0 := by
                rw [Finset.sdiff_eq_empty_iff_subset.mpr hJS, Finset.card_empty]
              rw [h2, hcard1, out_sdiff_sdiff_of_sub S M J (Finset.mem_powerset.mp hJ), h3]
              omega
            rw [hy _ _ hlt_deg, mul_zero, mul_zero]
        · simp
      · rfl
    have hz2 : (∑ e : LayerIdx (k + 1) N, (if bucket e = 2 then
        ∑ a ∈ Finset.Icc 1 (p ^ (e.1 : ℕ)),
          TowerMod.mulALin
            (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
              divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
                (p ^ (e.1 : ℕ) - a)) ∘ₗ TowerMod.eps e else 0) y (M, I)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hb2
      · simp only [LinearMap.sum_apply, LinearMap.comp_apply, TowerMod.mulALin_apply, Finset.sum_apply]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [TowerMod.mulA_apply]
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [TowerMod.eps_apply]
        split_ifs with heI
        · by_cases hJ0 : (divPow (v_in ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩) a *
              divPow (v_out ⟨e.2.1, Nat.lt_of_lt_of_le e.2.2 (hN (Fin.zero_le e.1))⟩)
                (p ^ (e.1 : ℕ) - a)).coeff J = 0
          · rw [hJ0, zero_mul]
          · have ha_mem := Finset.mem_Icc.mp ha
            have hlt_J := divPow_in_out_sdiff_lt S _ _ (hv_in_zero _)
              ha_mem.1 ha_mem.2 J hJ0
            have hlt_deg : tFilDeg p S bucket (M \ J) (I.erase e) < tFilDeg p S bucket M I := by
              unfold tFilDeg
              have h1 : ((I.erase e).filter fun e' => bucket e' = 1) = I.filter fun e' => bucket e' = 1 := by
                ext e'; simp only [Finset.mem_filter, Finset.mem_erase]
                refine ⟨fun ⟨⟨_, hI⟩, hb⟩ => ⟨hI, hb⟩, fun ⟨hI, hb⟩ => ⟨⟨?_, hI⟩, hb⟩⟩
                intro heq; subst heq; rw [hb2] at hb; cases hb
              have h2 : (I.filter fun e' => bucket e' = 2) =
                  insert e ((I.erase e).filter fun e' => bucket e' = 2) := by
                ext e'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · intro ⟨he'I, hb⟩
                  by_cases heq : e' = e
                  · exact Or.inl heq
                  · exact Or.inr ⟨⟨heq, he'I⟩, hb⟩
                · rintro (rfl | ⟨⟨_, he'I⟩, hb⟩)
                  · exact ⟨heI, hb2⟩
                  · exact ⟨he'I, hb⟩
              have hnot : e ∉ ((I.erase e).filter fun e' => bucket e' = 2) := by simp
              have hsum : (∑ e' ∈ I.filter fun e' => bucket e' = 2, p ^ (e'.1 : ℕ)) =
                  p ^ (e.1 : ℕ) + ∑ e' ∈ (I.erase e).filter fun e' => bucket e' = 2, p ^ (e'.1 : ℕ) := by
                rw [h2, Finset.sum_insert hnot]
              rw [h1, hsum, out_sdiff_sdiff_of_sub S M J (Finset.mem_powerset.mp hJ)]
              omega
            rw [hy _ _ hlt_deg, mul_zero, mul_zero]
        · simp
      · rfl
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hz1, hz2, zero_add]
  have hclimb : ∀ n : ℕ, ∀ x : TowerMod L' m (k + 1) N,
      IsTWeight p k h x → D_std x = 0 →
      ∃ z : TowerMod L' m (k + 1) N,
        IsTWeight p k (h - (p ^ (k + 1) : ℤ)) z ∧
        ∀ g < n, tFilProj p S bucket g (x - D_std z) = 0 := by
    intro n
    induction n with
    | zero =>
      intro x _ _
      refine ⟨0, fun _ _ _ => rfl, fun g hg => absurd hg (Nat.not_lt_zero g)⟩
    | succ n ih =>
      intro x hx_wt hx_cyc
      obtain ⟨z₁, hz₁_wt, hz₁_eq⟩ := ih x hx_wt hx_cyc
      let x₁ := x - D_std z₁
      have hx₁_wt : IsTWeight p k h x₁ := fun M I hne => by
        change x (M, I) - D_std z₁ (M, I) = 0
        have h1 := hx_wt M I hne
        have h2 := hD_wt (h - (p ^ (k + 1) : ℤ)) z₁ hz₁_wt M I (by
          rw [sub_add_cancel]; exact hne)
        rw [h1, h2, sub_zero]
      have hx₁_cyc : D_std x₁ = 0 := by
        dsimp only [x₁]
        rw [map_sub, hx_cyc, hD_sq, sub_zero]
      have hx₁_low : ∀ M' I', tFilDeg p S bucket M' I' < n → x₁ (M', I') = 0 := fun M' I' hlt => by
        have := congrFun (hz₁_eq _ hlt) (M', I')
        simpa [x₁] using this
      have htDpos_n : tFilProj p S bucket n (tDpos x₁) = 0 := by
        ext ⟨M, I⟩
        simp only [tFilProj_apply, Pi.zero_apply]
        split_ifs with hf
        · exact htDpos_lt x₁ M I fun M' I' hlt => hx₁_low M' I' (hf ▸ hlt)
        · rfl
      have htD0_cyc : tD0 (tFilProj p S bucket n x₁) = 0 := by
        rw [← htD0_fil]
        have hsum : tD0 x₁ = D_std x₁ - tDpos x₁ := by
          rw [hD_split]; simp
        rw [hsum, map_sub, hx₁_cyc, map_zero, zero_sub, htDpos_n, neg_zero]
      obtain ⟨y₀, hy₀_wt, hy₀_eq⟩ := htD0_van (tFilProj p S bucket n x₁)
        ⟨htFil_wt n h x₁ hx₁_wt, htD0_cyc⟩
      let y₀' := tFilProj p S bucket n y₀
      have hy₀'_wt : IsTWeight p k (h - (p ^ (k + 1) : ℤ)) y₀' := htFil_wt n _ y₀ hy₀_wt
      have htD0_y₀' : tD0 y₀' = tFilProj p S bucket n x₁ := by
        dsimp only [y₀']
        rw [← htD0_fil, hy₀_eq]
        ext ⟨M, I⟩
        simp only [tFilProj_apply]
        split_ifs <;> rfl
      refine ⟨z₁ + y₀', fun M I hne => ?_, fun g hg => ?_⟩
      · change z₁ (M, I) + y₀' (M, I) = 0
        rw [hz₁_wt M I hne, hy₀'_wt M I hne, add_zero]
      · have hy₀'_low : ∀ M' I', tFilDeg p S bucket M' I' ≠ n → y₀' (M', I') = 0 := fun M' I' hne => by
          simp [y₀', tFilProj_apply, hne]
        have htDpos_y₀'_le : ∀ M I, tFilDeg p S bucket M I ≤ n → tDpos y₀' (M, I) = 0 := fun M I hle =>
          htDpos_lt y₀' M I fun M' I' hlt => hy₀'_low M' I' (by omega)
        have hsub_eq : x - D_std (z₁ + y₀') = x₁ - D_std y₀' := by
          dsimp only [x₁]; rw [map_add]; abel
        rw [hsub_eq, map_sub]
        ext ⟨M, I⟩
        simp only [tFilProj_apply, Pi.sub_apply, Pi.zero_apply]
        split_ifs with hgf
        · have hD0_g : tD0 y₀' (M, I) = tFilProj p S bucket n x₁ (M, I) :=
            congrFun htD0_y₀' (M, I)
          have hDp_g : tDpos y₀' (M, I) = 0 := htDpos_y₀'_le M I (by omega)
          have hD_y0' : D_std y₀' (M, I) = tFilProj p S bucket n x₁ (M, I) := by
            rw [hD_split]; simp [hD0_g, hDp_g]
          rw [hD_y0', tFilProj_apply]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hlt | rfl
          · rw [ite_eq_right (by omega), sub_zero, hx₁_low M I (hgf ▸ hlt)]
          · rw [ite_eq_left hgf, sub_self]
        · exact sub_zero 0
  intro x ⟨hx_wt, hx_cyc⟩
  let Mmax := Fintype.card (LayerIdx (k + 1) N) * (1 + p ^ k) + m + 1
  obtain ⟨z, hz_wt, hz_eq⟩ := hclimb Mmax x hx_wt hx_cyc
  refine ⟨z, hz_wt, ?_⟩
  ext ⟨M, I⟩
  have hlt : tFilDeg p S bucket M I < Mmax :=
    Nat.lt_succ_of_le (tFilDeg_le hp.one_le S bucket M I)
  have h0 := congrFun (hz_eq _ hlt) (M, I)
  simp only [tFilProj_apply, ite_true, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
  exact h0.symm

/-- **Lemma `lem:fiber` (Nonzero Fiber Reduction, Lemma 10):**
    Suppose `u : Fin (N 0) → Fin m → L'` is linearly independent, `β` has a nonzero entry,
    `S = supp(∑ i, β i • u i)`, `eI : Fin m' ≃ {a : Fin m // a ∉ S}`, and every adapted
    projected zero-parameter complex `C_k^0(U')` vanishes below `b'`.
    Then the fiber complex `(C_k, towerDiff p k hN u (fun i => (β i) ^ (p ^ (k + 1))))`
    has vanishing cohomology for all weights `h < |S| + 1 - p ^ k + b'`. -/
theorem nonzero_fiber_reduction {p k m m' : ℕ} [CharP L' p] (hp : p.Prime)
    {N : Fin (k + 1) → ℕ} (hN : Antitone N)
    (u : Fin (N 0) → Fin m → L') (hli : LinearIndependent L' u)
    (β : Fin (N (Fin.last k)) → L') (hβ : ∃ i, β i ≠ 0)
    (S : Finset (Fin m))
    (hS : S = vecSupp (fun a => ∑ i : Fin (N (Fin.last k)),
      β i * u ⟨i.1, Nat.lt_of_lt_of_le i.2 (hN (Fin.zero_le (Fin.last k)))⟩ a))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (b' : ℤ)
    (hC0 : ∀ {N_out : Fin (k + 1) → ℕ} (hN_out : Antitone N_out)
      (u_out : Fin (N_out 0) → Fin m' → L'),
      LinearIndependent L' u_out →
      (∀ r : Fin (k + 1),
        rowSpace (Matrix.of (layerPrefix hN_out u_out r)) =
          Submodule.map (projOut eI) (layerSpace hN u r)) →
      ∀ h < b', TCohomVanishes p k (towerDiff p k hN_out u_out 0) h) :
    ∀ h < (S.card : ℤ) + 1 - (p ^ k : ℤ) + b',
      TCohomVanishes p k (towerDiff p k hN u (fun i => (β i) ^ (p ^ (k + 1)))) h := by
  obtain ⟨hrk_pos, v', isIn, N_out, hN_out, u_out, Φ, hv0, his0, _, hv_supp, _,
    hu_out_li, hu_out_span, ⟨outEmb, hout_false, hout_prefix, hout_surj, hu_out_eq⟩,
    hΦ_wt, hΦ_inv, hΦ_conj⟩ :=
    universal_fiber_conjugation hp hN u hli β hβ S hS eI
  have hS_supp : ∀ a : Fin m, a ∈ S ↔
      v' ⟨0, Nat.lt_of_lt_of_le hrk_pos (hN (Fin.zero_le (Fin.last k)))⟩ a ≠ 0 := by
    intro a
    rw [hv0, hS]
    simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hC0_u : ∀ h < b', TCohomVanishes p k (towerDiff p k hN_out u_out 0) h :=
    hC0 hN_out u_out hu_out_li hu_out_span
  intro h hh
  have htD0_van := leading_tD0_vanishes hp hN hN_out hrk_pos S eI v' isIn u_out
    hS_supp his0 outEmb hout_false hout_prefix hout_surj hu_out_eq b' hC0_u h hh
  have hD_std_van := tFil_climb_step_vanishes hp hN hrk_pos S v' isIn hS_supp his0 hv_supp
    (towerDiff_sq hp hN v' _) (fun h' y hy => towerDiff_isWeight hp.one_le hN v' _ hy) htD0_van
  exact tCohomVanishes_of_conj Φ hΦ_wt hΦ_inv hΦ_conj hD_std_van

end FiberLemmaHelpers

end AdditiveBases.PrimePower