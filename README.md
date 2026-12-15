# Additive Bases over Prime Fields via a Weighted Koszul Complex (Lean 4)

Complete Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization of the paper:

> **Additive bases over prime fields via a weighted Koszul complex**  
> Ziyang Zhou (Jimei University, Xiamen, Fujian, China)  
> Paper PDF: [`Additive_Bases.pdf`](./Additive_Bases.pdf)

## Main Formalized Results

All headline theorems, propositions, lemmas, and corollaries of the paper are formally proved with **zero `sorry`**, **zero custom axioms**, and **only the standard Lean axioms** `[propext, Classical.choice, Quot.sound]`:

1. **Theorem 1** (`AdditiveBases.theorem1_additive_basis`, `AdditiveBases.theorem1_additive_basis_multiset`, `AdditiveBases.theorem1_prescribed_coefficients`):  
   For every prime $p$ (including $p = 2$) and $n \ge 1$, from the multiset union of any $2p - 2$ linear bases of $\mathbb{F}_p^n$, deleting at most $p - 1$ arbitrary occurrences leaves a subset $J$ of size $n(p - 1)$ that is an additive basis and remains an additive basis under arbitrary individual nonzero rescalings. In particular, the coefficients of any $p - 1$ occurrences may be prescribed in advance in $\{0, 1\}$. This yields the dimension-independent bound $c(p) \le 2p - 2$ in the additive basis conjecture of Jaeger, Linial, Payan, and Tarsi.

2. **Theorem 2** (`AdditiveBases.theorem2_product_nonzero`, `AdditiveBases.theorem2_product_nonzero_of_supp`):  
   Over any field $K$ of odd prime characteristic $p$, in $A = K[x_1, \dots, x_m]/(x_1^2, \dots, x_m^2)$, if $U \subseteq A_1$ has dimension $n$ and $B(U) > 2(p - 1)n - p$ (equivalently $|\mathrm{supp}\,W| \ge (2\dim W - 1)(p - 1)$ for every nonzero $W \le U$), then $N(U) = \prod_{i=1}^n u_i^{p-1} \ne 0$ in $A$.

3. **Further Consequence** (`AdditiveBases.theorem2_further_consequence`, Section 7):  
   For homogeneous $f \in A_k$, if $B(U) > 2(p - 1)n - p + 2k$, then $f N(U) = 0 \iff f \in (u_1, \dots, u_n)$.

4. **Corollary 8 & List Consequences** (`AdditiveBases.corollary8_list_version`, `AdditiveBases.corollary8_kb_bases`, `AdditiveBases.corollary8_p_sub_one_bases_three_lists`, `AdditiveBases.corollary8_three_bases_p_ge_five`, `AdditiveBases.corollary8_three_bases_nonzero`):  
   Arbitrary nonempty coefficient lists $X_j \subseteq \mathbb{F}_p$ ($p$ odd) with $c_j = |X_j| - 1$ satisfying $\sum_{j : a_j \notin V^\perp} c_j \ge (2\dim V - 1)(p - 1)$ fill $\mathbb{F}_p^n$; in particular, $p - 1$ bases with arbitrary $3$-element lists suffice, and for $p \ge 5$, $3$ bases suffice with arbitrary lists of size $1 + \lceil 2(p - 1)/3 \rceil \le p - 1$ (including all-nonzero coefficient representations).

## Module Architecture

- [`AdditiveBases/SqZeroAlg.lean`](./AdditiveBases/SqZeroAlg.lean) — Square-zero algebra $A_m(R)$, universal squarefree coefficient bridge `toSqZero`, support invariant $B(U)$, equivalence with condition (1), and field-extension invariance of $B(U)$.
- [`AdditiveBases/Exterior.lean`](./AdditiveBases/Exterior.lean) — Free module $A_m(R) \otimes_R \bigwedge R^n$, exterior operators $\varepsilon_i, \iota_i$ (CAR and commutator $[\iota_i \iota_j, \varepsilon_k]$), weight grading $h = 2e + (p-2)a$, and weighted Koszul differential $D$ with $D^2 = 0$.
- [`AdditiveBases/Cohomology.lean`](./AdditiveBases/Cohomology.lean) — **Lemma 3** (long exact sequence, annihilator preservation, second grading $j = a + 2b$), field-extension cohomology transfer, and **Lemma 4** (local-ring Schur complement reduction & prime-localization residue-field fiber).
- [`AdditiveBases/OneDirection.lean`](./AdditiveBases/OneDirection.lean) — **Lemma 5** (homogeneous string decomposition of $A_S$ and vanishing below weight $s$).
- [`AdditiveBases/Fiber.lean`](./AdditiveBases/Fiber.lean) — **Lemma 6** (basis change, polynomial Koszul syzygy, conjugation by $1 \pm f \iota_i \iota_j$, Künneth contracting homotopy, and filtration climbing).
- [`AdditiveBases/FirstWeight.lean`](./AdditiveBases/FirstWeight.lean) — **Proposition 7** (strong induction on $n$ over all fields of characteristic $p$, Frobenius rank, and $S = \emptyset$ vs. $S \ne \emptyset$ cases).
- [`AdditiveBases/Nullstellensatz.lean`](./AdditiveBases/Nullstellensatz.lean) — Section 2 (Boolean cube alternating sum & $p = 2$ case) and Section 8 (column duplication factorial identity & multivariate Lagrange interpolation extraction).
- [`AdditiveBases/Theorem2.lean`](./AdditiveBases/Theorem2.lean) — Section 7 (injective connecting maps recovering $N(U)$ and the ideal-membership consequence).
- [`AdditiveBases/Applications.lean`](./AdditiveBases/Applications.lean) — Public statements and proofs of Theorem 1, prescribed coefficients, and Corollary 8 with all Section 8 corollaries.
- [`AdditiveBases.lean`](./AdditiveBases.lean) — Root library file importing all modules.
- [`Verify.lean`](./Verify.lean) — `#print axioms` audit for all 21 core lemmas/theorems plus concrete non-vacuity instantiations.

## Building & Verifying

Requires Lean `v4.36.0` (managed automatically via `elan` and `lean-toolchain`):

```bash
lake build AdditiveBases
lake env lean Verify.lean
```

`Verify.lean` checks that every core lemma and main theorem depends solely on `[propext, Classical.choice, Quot.sound]` and typechecks concrete non-vacuity instantiations for $p = 2$, $p = 3$, and $p = 5$.
