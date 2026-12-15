module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-
Copyright 2026 Ziyang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Challenge Statements — Additive Bases over Prime Fields via a Weighted Koszul Complex

This trusted, Mathlib-only challenge module states the headline results proved in `Solution.lean`:

1. `AdditiveBases.Palomar.green_26_open` — The open prime-field form of Ben Green's Open Problem 26
   (`Green26.green_26.variants.open` in `google-deepmind/formal-conjectures`): for every prime `p`,
   there is a constant `C` (independent of `n`) such that the sumset of any `C` cubes in `𝔽_p^n`
   equals all of `𝔽_p^n`.
2. `AdditiveBases.Palomar.additive_basis_conjecture` — The Jaeger–Linial–Payan–Tarsi Additive Basis
   Conjecture: for every prime `p`, there exists `c` independent of `n` such that the multiset union
   of any `c` linear bases of `𝔽_p^n` is an additive basis.
3. `AdditiveBases.Palomar.theorem1_main` — Theorem 1 of Ziyang Zhou, *"Additive bases over prime
   fields via a weighted Koszul complex"*: for every prime `p` and `n ≥ 1`, deleting at most
   `p - 1` occurrences from the multiset union of any `2p - 2` linear bases of `𝔽_p^n` leaves an
   additive basis of size `n(p - 1)` that stays an additive basis under arbitrary individual nonzero
   rescalings.
4. `AdditiveBases.Palomar.corollary8_p_sub_one_bases_three_lists` — Section 8 list consequence:
   for every odd prime `p`, `p - 1` linear bases of `𝔽_p^n` with arbitrary 3-element coefficient
   lists fill `𝔽_p^n`.
5. `AdditiveBases.Palomar.corollary8_three_bases_nonzero` — Section 8 nonzero-coefficient
   consequence: for every prime `p ≥ 5`, every vector in `𝔽_p^n` is represented as a linear
   combination of any 3 linear bases with all coefficients nonzero.
-/

namespace AdditiveBases.Palomar

open Set
open scoped BigOperators Pointwise

/-- The standard Boolean cube `{0, 1}^n` inside `𝔽_p^n = Fin n → ZMod p`. -/
def StandardCube {p : ℕ} [Fact p.Prime] (n : ℕ) : Set (Fin n → ZMod p) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- A cube in `𝔽_p^n` is the image of `StandardCube n` under a linear automorphism of `𝔽_p^n`
    (equivalently, the set of subset sums of a linear basis of `𝔽_p^n`). -/
def IsCube {p n : ℕ} [Fact p.Prime] (A : Set (Fin n → ZMod p)) : Prop :=
  ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p), A = φ '' StandardCube n

/-- **Green's Open Problem 26 (`Green26.green_26.variants.open`)**:
    For every prime `p`, there exists a constant `C` independent of `n` such that the sumset of
    any `C` cubes in `𝔽_p^n` covers `𝔽_p^n`. -/
theorem green_26_open :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ C : ℕ, ∀ (n : ℕ) (A : Fin C → Set (Fin n → ZMod p)),
        (∀ i, IsCube (A i)) → ∑ i, A i = Set.univ := by
  sorry

/-- **Additive Basis Conjecture** (Jaeger–Linial–Payan–Tarsi, 1992):
    For every prime `p`, there is a constant `c` independent of `n` such that the multiset union
    of any `c` bases of `𝔽_p^n` is an additive basis. -/
theorem additive_basis_conjecture :
    ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ (n : ℕ)
      (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
        ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  sorry

/-- **Theorem 1** (Ziyang Zhou, *Additive bases over prime fields via a weighted Koszul complex*):
    For every prime `p` and `n ≥ 1`, after deleting at most `p - 1` occurrences from the multiset
    union of `2p - 2` linear bases of `𝔽_p^n`, there remains a subset `J` of size `n(p - 1)` that
    stays an additive basis under arbitrary individual nonzero rescalings. -/
theorem theorem1_main {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (B : Fin (2 * p - 2) → Fin n → (Fin n → ZMod p))
    (hB : ∀ b : Fin (2 * p - 2), LinearIndependent (ZMod p) (B b))
    (del : Finset (Fin (2 * p - 2) × Fin n))
    (hdel : del.card ≤ p - 1) :
    ∃ J : Finset (Fin (2 * p - 2) × Fin n),
      Disjoint J del ∧ J.card = n * (p - 1) ∧
      ∀ c : Fin (2 * p - 2) × Fin n → ZMod p, (∀ q ∈ J, c q ≠ 0) →
        ∀ y : Fin n → ZMod p, ∃ I ⊆ J, ∑ q ∈ I, c q • B q.1 q.2 = y := by
  sorry

/-- **Corollary 8 (3-element lists on `p - 1` bases)**:
    For every odd prime `p`, `p - 1` linear bases of `𝔽_p^n` with arbitrary 3-element coefficient
    lists represent every vector in `𝔽_p^n`. -/
theorem corollary8_p_sub_one_bases_three_lists {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (B : Fin (p - 1) → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin (p - 1), LinearIndependent (ZMod p) (B t))
    (X : Fin (p - 1) × Fin n → Finset (ZMod p))
    (hX : ∀ q : Fin (p - 1) × Fin n, 3 ≤ (X q).card) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin (p - 1) × Fin n → ZMod p,
        (∀ q : Fin (p - 1) × Fin n, x q ∈ X q) ∧
        ∑ q : Fin (p - 1) × Fin n, x q • B q.1 q.2 = y := by
  sorry

/-- **Corollary 8 (all-nonzero coefficients on 3 bases)**:
    For every prime `p ≥ 5`, any 3 linear bases of `𝔽_p^n` represent every vector in `𝔽_p^n`
    using all occurrences with nonzero coefficients. -/
theorem corollary8_three_bases_nonzero {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (B : Fin 3 → Fin n → (Fin n → ZMod p))
    (hB : ∀ t : Fin 3, LinearIndependent (ZMod p) (B t)) :
    ∀ y : Fin n → ZMod p,
      ∃ x : Fin 3 × Fin n → ZMod p,
        (∀ q : Fin 3 × Fin n, x q ≠ 0) ∧
        ∑ q : Fin 3 × Fin n, x q • B q.1 q.2 = y := by
  sorry

end AdditiveBases.Palomar
