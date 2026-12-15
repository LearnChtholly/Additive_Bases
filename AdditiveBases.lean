module

/-
  AdditiveBases.lean
  Root module for the Lean 4 formalization of:
    "Additive bases over prime fields via a weighted Koszul complex" (15 December 2026).

  Module structure:
  - `AdditiveBases.SqZeroAlg`       : Square-zero algebra `A`, `toSqZero`, support & `B(U)` invariance
  - `AdditiveBases.Exterior`        : `ExtMod`, CAR (`eps`, `iota`), weight grading, Koszul differential `D^2 = 0`
  - `AdditiveBases.Cohomology`      : Lemma 3 (connecting exact sequence & `j`-grading), Lemma 4 (Schur complement & fiber)
  - `AdditiveBases.OneDirection`    : Lemma 5 (one-direction homogeneous string decomposition)
  - `AdditiveBases.Fiber`           : Lemma 6 (basis change, polynomial Koszul syzygy, Künneth homotopy, filtration)
  - `AdditiveBases.FirstWeight`     : Proposition 7 (first nonzero weight bound by induction on `n`)
  - `AdditiveBases.Nullstellensatz` : Section 2 (Boolean cube / `p = 2`) & Section 8 (Lagrange / duplication)
  - `AdditiveBases.Theorem2`        : Theorem 2 (`N(U) ≠ 0`) and "A further consequence" (`f N(U) = 0 ↔ f ∈ (u₁,...,uₙ)`)
  - `AdditiveBases.Applications`    : Theorem 1 (additive bases + prescribed coeffs) & Corollary 8 (list versions)
-/
public import AdditiveBases.SqZeroAlg
public import AdditiveBases.Exterior
public import AdditiveBases.Cohomology
public import AdditiveBases.OneDirection
public import AdditiveBases.Fiber
public import AdditiveBases.FirstWeight
public import AdditiveBases.Nullstellensatz
public import AdditiveBases.Theorem2
public import AdditiveBases.Applications
