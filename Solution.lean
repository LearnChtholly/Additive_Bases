module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import AdditiveBases

@[expose] public section

/-
Copyright 2026 Ziyang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Proved Solutions for `Challenge.lean`

Each definition and theorem below has the exact same type as its counterpart in `Challenge.lean`
and is proved without `sorry` from the `AdditiveBases` library using only the three standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace AdditiveBases.Palomar

open Set
open scoped BigOperators Classical Pointwise

/-- The standard Boolean cube `{0, 1}^n` inside `𝔽_p^n = Fin n → ZMod p`. -/
def StandardCube {p : ℕ} [Fact p.Prime] (n : ℕ) : Set (Fin n → ZMod p) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- A cube in `𝔽_p^n` is the image of `StandardCube n` under a linear automorphism of `𝔽_p^n`
    (equivalently, the set of subset sums of a linear basis of `𝔽_p^n`). -/
def IsCube {p n : ℕ} [Fact p.Prime] (A : Set (Fin n → ZMod p)) : Prop :=
  ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p), A = φ '' StandardCube n

theorem green_26_open :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ C : ℕ, ∀ (n : ℕ) (A : Fin C → Set (Fin n → ZMod p)),
        (∀ i, IsCube (A i)) → ∑ i, A i = Set.univ := by
  intro p hp_fact
  have hp : p.Prime := hp_fact.out
  refine ⟨2 * p - 2, ?_⟩
  intro n A hA
  ext v
  simp only [Set.mem_univ, iff_true]
  choose φ hφ using hA
  have hsum_mem : ∀ S : Finset (Fin (2 * p - 2) × Fin n),
      (∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p))) ∈ ∑ i : Fin (2 * p - 2), A i := by
    intro S
    let g : Fin (2 * p - 2) → (Fin n → ZMod p) := fun i =>
      φ i (fun j => if (i, j) ∈ S then (1 : ZMod p) else 0)
    have hmem : (∑ i : Fin (2 * p - 2), g i) ∈ ∑ i : Fin (2 * p - 2), A i := by
      refine Set.finsetSum_mem_finsetSum Finset.univ A g fun i _ => ?_
      rw [hφ i]
      refine ⟨fun j => if (i, j) ∈ S then (1 : ZMod p) else 0, ?_, rfl⟩
      intro j
      by_cases h : (i, j) ∈ S
      · right; simp [h]
      · left; simp [h]
    have hsum_eq : ∑ i : Fin (2 * p - 2), g i = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
      have hg : ∀ i : Fin (2 * p - 2),
          g i = ∑ j : Fin n, if (i, j) ∈ S then φ i (Pi.single j (1 : ZMod p)) else 0 := by
        intro i
        have hvec : (fun j : Fin n => if (i, j) ∈ S then (1 : ZMod p) else 0) =
            ∑ j : Fin n, if (i, j) ∈ S then Pi.single j (1 : ZMod p) else 0 := by
          ext k
          simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single k]
          · by_cases h : (i, k) ∈ S <;> simp [h]
          · intro j _ hjk
            by_cases h : (i, j) ∈ S <;> simp [h, Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact absurd (Finset.mem_univ k) h
        change φ i (fun j => if (i, j) ∈ S then (1 : ZMod p) else 0) = _
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (i, j) ∈ S <;> simp [h]
      calc ∑ i : Fin (2 * p - 2), g i
          = ∑ i : Fin (2 * p - 2), ∑ j : Fin n,
              if (i, j) ∈ S then φ i (Pi.single j (1 : ZMod p)) else 0 :=
                Finset.sum_congr rfl fun i _ => hg i
        _ = ∑ x : Fin (2 * p - 2) × Fin n,
              if x ∈ S then φ x.1 (Pi.single x.2 (1 : ZMod p)) else 0 :=
                (Fintype.sum_prod_type
                  (fun x : Fin (2 * p - 2) × Fin n =>
                    if x ∈ S then φ x.1 (Pi.single x.2 (1 : ZMod p)) else 0)).symm
        _ = ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) := by
              rw [← Finset.sum_filter]
              have hf : (Finset.univ.filter fun x : Fin (2 * p - 2) × Fin n => x ∈ S) = S := by
                ext x; simp
              rw [hf]
    rwa [← hsum_eq]
  by_cases hn : n = 0
  · subst hn
    have hv0 : v = ∑ x ∈ (∅ : Finset (Fin (2 * p - 2) × Fin 0)),
        φ x.1 (Pi.single x.2 (1 : ZMod p)) := Subsingleton.elim _ _
    rw [hv0]
    exact hsum_mem ∅
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p) :=
      fun i j => φ i (Pi.single j (1 : ZMod p))
    have hB : ∀ i : Fin (2 * p - 2), LinearIndependent (ZMod p) (B i) := fun i => by
      simpa [B, Function.comp_def, Pi.basisFun_apply] using
        ((Pi.basisFun (ZMod p) (Fin n)).linearIndependent).map' (φ i).toLinearMap (φ i).ker
    obtain ⟨J, _, _, hJ⟩ :=
      AdditiveBases.theorem1_additive_basis_multiset hp hn1 B hB ∅ (Nat.zero_le _)
    obtain ⟨S, _, hS⟩ := hJ (fun _ => (1 : ZMod p)) (fun _ _ => one_ne_zero) v
    have hS' : ∑ x ∈ S, φ x.1 (Pi.single x.2 (1 : ZMod p)) = v := by
      simpa only [one_smul] using hS
    rw [← hS']
    exact hsum_mem S

theorem additive_basis_conjecture :
    ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ (n : ℕ)
      (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
        ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨2 * p - 2, ?_⟩
  intro n b v
  by_cases hn : n = 0
  · subst hn
    exact ⟨∅, Subsingleton.elim _ _⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    obtain ⟨J, _, _, hJ⟩ := AdditiveBases.theorem1_additive_basis_multiset hp hn1
      (fun i j => b i j) (fun i => (b i).linearIndependent) ∅ (Nat.zero_le _)
    obtain ⟨S, _, hS⟩ := hJ (fun _ => (1 : ZMod p)) (fun _ _ => one_ne_zero) v
    exact ⟨S, by simpa only [one_smul] using hS⟩

theorem theorem1_main {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1) :
    ∃ J : Finset (Fin (2 * p - 2) × Fin n),
      Disjoint J del ∧ J.card = n * (p - 1) ∧
      ∀ c : Fin (2 * p - 2) × Fin n → ZMod p, (∀ q ∈ J, c q ≠ 0) →
        ∀ y : Fin n → ZMod p, ∃ I ⊆ J, ∑ q ∈ I, c q • B q.1 q.2 = y :=
  AdditiveBases.theorem1_additive_basis_multiset hp hn B hB del hdel

theorem corollary8_p_sub_one_bases_three_lists {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (B : Fin (p - 1) → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin (p - 1), LinearIndependent (ZMod p) (B t))
    (X : Fin (p - 1) × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin (p - 1) × Fin n, 3 ≤ (X q).card) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin (p - 1) × Fin n → ZMod p,
        (∀ q : Fin (p - 1) × Fin n, x q ∈ X q) ∧
        ∑ q : Fin (p - 1) × Fin n, x q • B q.1 q.2 = y :=
  AdditiveBases.corollary8_p_sub_one_bases_three_lists hp hp2 B hB X hX

theorem corollary8_three_bases_nonzero {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (B : Fin 3 → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin 3, LinearIndependent (ZMod p) (B t)) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin 3 × Fin n → ZMod p,
        (∀ q : Fin 3 × Fin n, x q ≠ 0) ∧
        ∑ q : Fin 3 × Fin n, x q • B q.1 q.2 = y :=
  AdditiveBases.corollary8_three_bases_nonzero hp hp5 B hB

end AdditiveBases.Palomar
