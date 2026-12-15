module

/-
  Verify.lean
  Axiom audit and concrete non-vacuity instantiation check for the AdditiveBases formalization.
-/
public import AdditiveBases

@[expose] public section

#print axioms AdditiveBases.lemma3_vanishing
#print axioms AdditiveBases.lemma3_connecting_lift
#print axioms AdditiveBases.lemma3_connecting_lift_jDeg
#print axioms AdditiveBases.lemma3_connecting_inj
#print axioms AdditiveBases.lemma4_local
#print axioms AdditiveBases.lemma4_prime_fiber
#print axioms AdditiveBases.lemma5_one_direction
#print axioms AdditiveBases.lemma6_fiber
#print axioms AdditiveBases.proposition7
#print axioms AdditiveBases.theorem2_general
#print axioms AdditiveBases.theorem2_product_nonzero
#print axioms AdditiveBases.theorem2_product_nonzero_of_supp
#print axioms AdditiveBases.theorem2_further_consequence
#print axioms AdditiveBases.theorem1_additive_basis
#print axioms AdditiveBases.theorem1_additive_basis_multiset
#print axioms AdditiveBases.theorem1_prescribed_coefficients
#print axioms AdditiveBases.corollary8_list_version
#print axioms AdditiveBases.corollary8_kb_bases
#print axioms AdditiveBases.corollary8_p_sub_one_bases_three_lists
#print axioms AdditiveBases.corollary8_three_bases_p_ge_five
#print axioms AdditiveBases.corollary8_three_bases_nonzero

-- Concrete non-vacuity check: instantiate Theorem 1 at `p = 3`, `n = 2` with 4 copies of
-- the standard basis of `𝔽_3^2` and 2 deletions!
section NonVacuity

private def stdBasis2 : Fin 2 → (Fin 2 → ZMod 3) := fun i j => if i = j then 1 else 0

private lemma stdBasis2_li : LinearIndependent (ZMod 3) stdBasis2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stdBasis2] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

example :
    let B : Fin 4 → Fin 2 → (Fin 2 → ZMod 3) := fun _ => stdBasis2
    let del : Finset (Fin 4 × Fin 2) := {(0, 0), (1, 1)}
    let m := Fintype.card {q : Fin 4 × Fin 2 // q ∈ (Finset.univ : Finset (Fin 4 × Fin 2)) \ del}
    let e : Fin m ≃ {q : Fin 4 × Fin 2 // q ∈ (Finset.univ : Finset (Fin 4 × Fin 2)) \ del} :=
      (Fintype.equivFin _).symm
    ∃ J : Finset (Fin m), J.card = 4 ∧
      ∀ c : Fin m → ZMod 3, (∀ j ∈ J, c j ≠ 0) →
        AdditiveBases.IsAdditiveBasis (fun j => c j • B (e j).1.1 (e j).1.2) J := by
  intro B del m e
  have hdel : del.card ≤ 3 - 1 := by decide
  exact AdditiveBases.theorem1_additive_basis (p := 3) (n := 2) Nat.prime_three (by omega)
    B (fun _ => stdBasis2_li) del hdel e

-- Concrete non-vacuity check for Corollary 8 (3 bases nonzero representation) at `p = 5`, `n = 1`!
private def stdBasis1 : Fin 1 → (Fin 1 → ZMod 5) := fun _ _ => 1

private lemma stdBasis1_li : LinearIndependent (ZMod 5) stdBasis1 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc 0
  fin_cases i
  simpa [stdBasis1] using hi

example (y : Fin 1 → ZMod 5) :
    ∃ x : Fin 3 × Fin 1 → ZMod 5,
      (∀ q : Fin 3 × Fin 1, x q ≠ 0) ∧
      ∑ q : Fin 3 × Fin 1, x q • stdBasis1 q.2 = y :=
  AdditiveBases.corollary8_three_bases_nonzero (p := 5) (n := 1) Nat.prime_five (by omega)
    (fun _ => stdBasis1) (fun _ => stdBasis1_li) y

-- Concrete non-vacuity check for Theorem 1 (`p = 2` branch, index-free form) at `p = 2, n = 2`!
private def stdBasis2_2 : Fin 2 → (Fin 2 → ZMod 2) := fun i j => if i = j then 1 else 0

private lemma stdBasis2_2_li : LinearIndependent (ZMod 2) stdBasis2_2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stdBasis2_2] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

example :
    ∃ J : Finset (Fin 2 × Fin 2),
      Disjoint J {(0, 0)} ∧ J.card = 2 ∧
      ∀ c : Fin 2 × Fin 2 → ZMod 2, (∀ q ∈ J, c q ≠ 0) →
        ∀ y : Fin 2 → ZMod 2, ∃ I ⊆ J, ∑ q ∈ I, c q • stdBasis2_2 q.2 = y :=
  AdditiveBases.theorem1_additive_basis_multiset (p := 2) (n := 2) Nat.prime_two (by omega)
    (fun _ => stdBasis2_2) (fun _ => stdBasis2_2_li) {(0, 0)} (by decide)

end NonVacuity
