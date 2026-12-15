module

/-
Copyright 2026 Ziyang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

@[expose] public section

/-!
# Shared Definitions for the Additive Basis Conjecture Formalization

This Mathlib-only module provides the `StandardCube` and `IsCube` definitions used to state
Green's Open Problem 26 (`FormalConjectures/GreensOpenProblems/26.lean`), matching the exact
definitions in `google-deepmind/formal-conjectures`.
-/

namespace AdditiveBases.Palomar

open Set
open scoped Pointwise

/-- The standard Boolean cube `{0, 1}^n` inside `𝔽_p^n = Fin n → ZMod p`. -/
def StandardCube {p : ℕ} [Fact p.Prime] (n : ℕ) : Set (Fin n → ZMod p) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- A cube in `𝔽_p^n` is the image of `StandardCube n` under a linear automorphism of `𝔽_p^n`
    (equivalently, the set of subset sums of a linear basis of `𝔽_p^n`). -/
def IsCube {p n : ℕ} [Fact p.Prime] (A : Set (Fin n → ZMod p)) : Prop :=
  ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p), A = φ '' StandardCube n

end AdditiveBases.Palomar
