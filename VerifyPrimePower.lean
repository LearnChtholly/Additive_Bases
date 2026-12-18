module

/-
  VerifyPrimePower.lean
  Axiom audit and concrete non-vacuity instantiations for the PrimePower formalization
  of `Additive_Bases_Complete.pdf`.
-/
public import PrimePower

@[expose] public section

#print axioms AdditiveBases.PrimePower.tower_first_weight
#print axioms AdditiveBases.PrimePower.tower_prod_ne_zero
#print axioms AdditiveBases.PrimePower.tower_prod_divPow_ne_zero
#print axioms AdditiveBases.PrimePower.corollary_one_layer_support
#print axioms AdditiveBases.PrimePower.annihilator_low_degree
#print axioms AdditiveBases.PrimePower.theorem_main_pgroup
#print axioms AdditiveBases.PrimePower.theorem_main_pgroup_equiv
#print axioms AdditiveBases.PrimePower.theorem_prime_field
#print axioms AdditiveBases.PrimePower.corollary_all_prime_powers
#print axioms AdditiveBases.PrimePower.single_basis_zmod2
#print axioms AdditiveBases.PrimePower.prop_lower_bound
#print axioms AdditiveBases.PrimePower.corollary_lists_prime_field
#print axioms AdditiveBases.PrimePower.corollary_p_sub_one_combinations
#print axioms AdditiveBases.PrimePower.corollary_p_sub_one_lower_bound

section NonVacuity

open AdditiveBases.PrimePower

-- 1. Cyclic p-power group `ℤ/4ℤ` (`p = 2, k = 2`, 7 bases, 3 deletions -> size 3)
example :
    let lvl : Fin 1 → ℕ := fun _ => 2
    let B : Fin 7 → Fin 1 → PGroupModel 2 lvl := fun _ _ _ => (1 : ZMod 4)
    let del : Finset (Fin 7 × Fin 1) := {(0, 0), (1, 0), (2, 0)}
    let m := Fintype.card {q : Fin 7 × Fin 1 // q ∈ (Finset.univ : Finset _) \ del}
    let e : Fin m ≃ {q : Fin 7 × Fin 1 // q ∈ (Finset.univ : Finset _) \ del} :=
      (Fintype.equivFin _).symm
    ∃ J : Finset (Fin m), J.card = 3 ∧
      ∀ (w : Fin m → PGroupModel 2 lvl) (lam : Fin m → ℤ),
        (∀ a ∈ J, ¬ ((2 : ℤ) ∣ lam a)) →
        (∃ c : ZMod 2, c ≠ 0 ∧
          ∏ a ∈ J, (AddMonoidAlgebra.single (lam a • B (e a).1.1 (e a).1.2 + (2 : ℤ) • w a)
            (1 : ZMod 2) - 1) = c • sigmaG (PGroupModel 2 lvl) 2) ∧
        (∀ y : PGroupModel 2 lvl,
          ∃ I ⊆ J, ∑ a ∈ I, (lam a • B (e a).1.1 (e a).1.2 + (2 : ℤ) • w a) = y) := by
  intro lvl B del m e
  have hB : ∀ t : Fin 7, IsDirectSumBasis (B t) := fun _ =>
    ⟨fun _ => 4, fun _ => by norm_num, AddEquiv.refl _, fun a => by
      fin_cases a; ext j; fin_cases j; rfl⟩
  have hdel : del.card ≤ 2 ^ 2 - 1 := by decide
  have hdeg : groupNilpDeg 2 lvl = 3 := by simp [groupNilpDeg, lvl]
  rw [← hdeg]
  exact theorem_main_pgroup Nat.prime_two (k := 2) (by omega)
    (fun _ => by omega) (fun _ => le_rfl) B hB del hdel e

-- 2. Free module `(ℤ/8ℤ)^1` (`p = 2, k = 3`, Corollary 3: 17 bases fill `ℤ/8ℤ`)
example :
    ∀ y : Fin 1 → ZMod 8,
      ∃ I : Finset (Fin 17 × Fin 1),
        ∑ q ∈ I, (Pi.basisFun (ZMod 8) (Fin 1)) q.2 = y :=
  fun y => corollary_all_prime_powers (p := 2) (k := 3) (n := 1)
    Nat.prime_two (by omega) (fun _ => Pi.basisFun (ZMod 8) (Fin 1)) y

-- 3. `𝔽_9` / `(ℤ/9ℤ)^1` (`p = 3, k = 2`, Corollary 3: 18 bases fill `ℤ/9ℤ`)
example :
    ∀ y : Fin 1 → ZMod 9,
      ∃ I : Finset (Fin 18 × Fin 1),
        ∑ q ∈ I, (Pi.basisFun (ZMod 9) (Fin 1)) q.2 = y :=
  fun y => corollary_all_prime_powers (p := 3) (k := 2) (n := 1)
    Nat.prime_three (by omega) (fun _ => Pi.basisFun (ZMod 9) (Fin 1)) y

-- 4. Mixed-exponent `p`-group `ℤ/2ℤ × ℤ/4ℤ` (`p = 2, k = 2, lvl = ![1, 2]`, unsorted!)
example :
    let lvl : Fin 2 → ℕ := ![1, 2]
    let e0 : PGroupModel 2 lvl := fun j => if j = 0 then (1 : ZMod (2 ^ lvl j)) else 0
    let e1 : PGroupModel 2 lvl := fun j => if j = 1 then (1 : ZMod (2 ^ lvl j)) else 0
    let bstd : Fin 2 → PGroupModel 2 lvl := fun i => if i = 0 then e0 else e1
    let B : Fin 7 → Fin 2 → PGroupModel 2 lvl := fun _ => bstd
    let del : Finset (Fin 7 × Fin 2) := {(0, 0), (1, 1), (2, 0)}
    let m := Fintype.card {q : Fin 7 × Fin 2 // q ∈ (Finset.univ : Finset _) \ del}
    let e : Fin m ≃ {q : Fin 7 × Fin 2 // q ∈ (Finset.univ : Finset _) \ del} :=
      (Fintype.equivFin _).symm
    ∃ J : Finset (Fin m), J.card = 4 ∧
      ∀ (w : Fin m → PGroupModel 2 lvl) (lam : Fin m → ℤ),
        (∀ a ∈ J, ¬ ((2 : ℤ) ∣ lam a)) →
        (∃ c : ZMod 2, c ≠ 0 ∧
          ∏ a ∈ J, (AddMonoidAlgebra.single (lam a • B (e a).1.1 (e a).1.2 + (2 : ℤ) • w a)
            (1 : ZMod 2) - 1) = c • sigmaG (PGroupModel 2 lvl) 2) ∧
        (∀ y : PGroupModel 2 lvl,
          ∃ I ⊆ J, ∑ a ∈ I, (lam a • B (e a).1.1 (e a).1.2 + (2 : ℤ) • w a) = y) := by
  intro lvl e0 e1 bstd B del m e
  have hB : ∀ t : Fin 7, IsDirectSumBasis (B t) := fun _ =>
    ⟨fun j => 2 ^ lvl j, fun j => by fin_cases j <;> decide, AddEquiv.refl _, fun a => by
      fin_cases a <;> ext j <;> fin_cases j <;> simp [B, bstd, e0, e1]⟩
  have hdel : del.card ≤ 2 ^ 2 - 1 := by decide
  have hdeg : groupNilpDeg 2 lvl = 4 := by
    simp [groupNilpDeg, lvl, Fin.sum_univ_two]
  rw [← hdeg]
  exact theorem_main_pgroup Nat.prime_two (k := 2) (by omega)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) B hB del hdel e

end NonVacuity
