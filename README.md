# Additive Bases via Weighted Koszul Complexes (Lean 4)

Complete Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization of additive bases over prime fields (`v1.0.0`) and finite abelian $p$-groups & prime powers (`v2.0.0`).

> **v2.0.0 Paper (`PrimePower.*`):**  
> **Additive bases in finite abelian $p$-groups via weighted Koszul complexes**  
> Ziyang Zhou (Jimei University, Xiamen, Fujian, China)  
> Paper PDF: [`Additive_Bases_Complete_Revised.pdf`](./Additive_Bases_Complete_Revised.pdf) (revised edition)  
> Previous edition: [`Additive_Bases_Complete.pdf`](./Additive_Bases_Complete.pdf)
>
> **v1.0.0 Paper (`AdditiveBases.*`, pinned at `c75b5333775622fbff7b2067e48ef223cb99db21`):**  
> **Additive bases over prime fields via a weighted Koszul complex**  
> Paper PDF: [`Additive_Bases.pdf`](./Additive_Bases.pdf)

> [!NOTE]
> All v1.0.0 / Palomar Registry files ([`AdditiveBases.lean`](./AdditiveBases.lean), [`AdditiveBases/`](./AdditiveBases), [`Verify.lean`](./Verify.lean), [`Challenge.lean`](./Challenge.lean), [`Solution.lean`](./Solution.lean), [`comparator.json`](./comparator.json), [`formalization.yaml`](./formalization.yaml), and [`lean-toolchain`](./lean-toolchain)) are kept **completely untouched** relative to commit `c75b5333775622fbff7b2067e48ef223cb99db21` (`v1.0.0`).

---

## v2.0.0 (`PrimePower`): Finite Abelian $p$-Groups & Prime Powers

All main theorems, lemmas, propositions, and corollaries of [`Additive_Bases_Complete.pdf`](./Additive_Bases_Complete.pdf) are formally proved with **zero `sorry`**, **zero custom axioms**, and **only the standard Lean axioms** `[propext, Classical.choice, Quot.sound]`, verified by [`VerifyPrimePower.lean`](./VerifyPrimePower.lean):

1. **Theorem 2** (`AdditiveBases.PrimePower.theorem_main_pgroup`, `theorem_main_pgroup_equiv`):  
   Let $G = \bigoplus_{i=1}^n \langle e_i \rangle$ be a finite abelian $p$-group ($p$ prime, including $p = 2$) with $\mathrm{ord}(e_i) = p^{s_i}$, $1 \le s_i \le k$, exponent $q = p^k$, and nilpotency degree $N_G = \sum_{i=1}^n (p^{s_i} - 1)$. Deleting at most $q - 1$ elements from the multiset union of any $2q + q/p - 3$ direct-sum bases of $G$ leaves a subset $J$ of size $N_G$ giving both a nonzero group-ring certificate
   $$\prod_{a \in J} ([v'_a] - 1) = c\,\Sigma_G \quad (c \in \mathbb{F}_p^\times)$$
   and an additive basis of $G$ for every perturbation $v'_a = \lambda_a v_a + p w_a$ ($\lambda_a \in \mathbb{Z}$, $p \nmid \lambda_a$, $w_a \in G$).

2. **Theorem 1** (`AdditiveBases.PrimePower.theorem_prime_field`):  
   Derived uniformly for all primes $p$ (including $p = 2$) as the $k = 1$ specialization of Theorem 2: from $2p - 2$ linear bases of $\mathbb{F}_p^n$ with $\le p - 1$ deletions, a subset $J$ of size $n(p - 1)$ remains an additive basis under arbitrary individual nonzero rescalings.

3. **Corollary 3** (`AdditiveBases.PrimePower.corollary_all_prime_powers`, `single_basis_zmod2`, `prop_lower_bound`):  
   For every prime power $q = p^k \ge 3$, $q \le c(q) \le 2q + q/p - 3$, and $c(2) = 1$ (`single_basis_zmod2`); more generally, for every integer $m \ge 3$, `prop_lower_bound` constructs $m - 1$ free-module bases of $(\mathbb{Z}/m\mathbb{Z})^2$ missing $(m - 1, 0)$.

4. **Theorem 4 & Corollary 5 & Section 7.1** (`AdditiveBases.PrimePower.tower_prod_ne_zero`, `tower_prod_divPow_ne_zero`, `corollary_one_layer_support`, `annihilator_low_degree`, `tower_first_weight`):  
   Nonvanishing of the divided-power tower product $\prod u_i^{[p^{s_i} - 1]}$ in characteristic $p \ge 2$ under prefix sharpness $B_r = 2 D_{r-1}$ ($1 \le r \le k$) and $B_{k+1} > 2 D_k - p^{k+1}$, Proposition 12 cohomological vanishing of $C_{k+1}$ and $C_{k+1}^0$, the $k = 0$ support criterion (`corollary_one_layer_support`), and the low-degree annihilator characterization $f \cdot N(U) = 0 \iff f \in (u_1, \dots, u_n)$.

5. **Corollary 13** (`AdditiveBases.PrimePower.corollary_lists_prime_field`):  
   List-coefficient extension over $\mathbb{F}_p$ proved uniformly for **all primes $p \ge 2$** (including $p = 2$).

6. **Corollary 14** (`AdditiveBases.PrimePower.corollary_p_sub_one_combinations`, `corollary_p_sub_one_lower_bound`):  
   With $K_B = \frac{2(p^k - 1)}{p - 1} + \frac{p^{k-1} - 1}{p - 1}$ direct-sum bases and $\le \Delta_B = \frac{p^k - 1}{p - 1}$ deletions, one obtains exponents $\alpha_a \in \{0, \dots, p - 1\}$ summing to $N_G$ with $\prod_a ([v'_a] - 1)^{\alpha_a} = c\,\Sigma_G \ne 0$; conversely, $K_{\mathrm{alg}}(p^2) \ge p + 2$ on $(\mathbb{Z}/p^2\mathbb{Z})^2$.

### `PrimePower` Module Architecture

- [`PrimePower/DividedPower.lean`](./PrimePower/DividedPower.lean) — Divided powers $u^{[r]}$ in $A_m(R)$, characteristic-$p$ identities ($y^p = 0$, $u^{[p^r - 1]} = (-1)^r \prod_{a < r} (u^{[p^a]})^{p - 1}$, Frobenius expansion $\bmod\,(u_\ell^{[p^a]} : a < s)$), and $\sum_{b<p} x^b y^{p-1-b} = (x-y)^{p-1}$.
- [`PrimePower/GroupRing.lean`](./PrimePower/GroupRing.lean) — Finite abelian $p$-group model `PGroupModel p lvl`, direct-sum bases `IsDirectSumBasis`, truncated polynomial ring isomorphism $\mathbb{F}_p[G] \simeq \mathbb{F}_p[t_1,\dots,t_n]/(t_i^{p^{s_i}})$, $\Sigma_G$ mapping, and group-ring/additive-basis certificates.
- [`PrimePower/StringLemma.lean`](./PrimePower/StringLemma.lean) — Generalized prime-power string algebra $A_S^{(k)}$, divided-power Frobenius basis, and cohomology vanishing below degree $s$.
- [`PrimePower/Tower.lean`](./PrimePower/Tower.lean) — Iterated $(k+1)$-layer weighted Koszul tower `TowerMod`, grading `towerWeight` and `jTowerWeight`, CAR identities, differential $D_{k+1}$, field-extension transfer, abstract Cut Lemma, prime-fiber theorem (`tower_prime_fiber`), and zero-shift bigrading transfer.
- [`PrimePower/FiberReduction.lean`](./PrimePower/FiberReduction.lean) — Nested adapted basis (`exists_adapted_nested_basis`), universal tower conjugations (`towerTransvOp`, `towerDiagOp`, `towerIotaIotaOp`, `towerEpsIotaOp`), and nonzero fiber reduction.
- [`PrimePower/FiberLemma.lean`](./PrimePower/FiberLemma.lean) — Full fiber theorem (`tower_fiber_theorem`) combining the nonzero and zero-fiber reductions across all layers $0 \le r \le k$.
- [`PrimePower/FirstWeight.lean`](./PrimePower/FirstWeight.lean) — Nested flag invariants $A_j, E_j, D_r, B_{k+1}$ and **Proposition 12** (`tower_first_weight`).
- [`PrimePower/Nonvanishing.lean`](./PrimePower/Nonvanishing.lean) — **Theorem 4** (`tower_prod_ne_zero`, `tower_prod_divPow_ne_zero`), **Corollary 5** (`corollary_one_layer_support`), and **Section 7.1** (`annihilator_low_degree`).
- [`PrimePower/Main.lean`](./PrimePower/Main.lean) — **Theorems 1–2** and **Corollaries 3, 13, 14** (including lower bounds).
- [`PrimePower.lean`](./PrimePower.lean) — Root library importing all 9 `PrimePower.*` modules.
- [`VerifyPrimePower.lean`](./VerifyPrimePower.lean) — `#print axioms` audit for all 14 main `PrimePower.*` theorems/corollaries plus concrete instantiations on $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$, and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.

---

## v1.0.0 (`AdditiveBases`): Prime Fields via a Weighted Koszul Complex

Preserved intact at tag `v1.0.0` (commit `c75b5333775622fbff7b2067e48ef223cb99db21`):

- [`AdditiveBases/SqZeroAlg.lean`](./AdditiveBases/SqZeroAlg.lean) — Square-zero algebra $A_m(R)$, support invariant $B(U)$, field-extension invariance.
- [`AdditiveBases/Exterior.lean`](./AdditiveBases/Exterior.lean) — Exterior module $A_m(R) \otimes_R \bigwedge R^n$ and weighted Koszul differential $D$.
- [`AdditiveBases/Cohomology.lean`](./AdditiveBases/Cohomology.lean) — Lemma 3 and Lemma 4.
- [`AdditiveBases/OneDirection.lean`](./AdditiveBases/OneDirection.lean) — Lemma 5 (string decomposition).
- [`AdditiveBases/Fiber.lean`](./AdditiveBases/Fiber.lean) — Lemma 6 (conjugation and Künneth homotopy).
- [`AdditiveBases/FirstWeight.lean`](./AdditiveBases/FirstWeight.lean) — Proposition 7.
- [`AdditiveBases/Nullstellensatz.lean`](./AdditiveBases/Nullstellensatz.lean) — Section 2 and Section 8 column-duplication/Lagrange extraction.
- [`AdditiveBases/Theorem2.lean`](./AdditiveBases/Theorem2.lean) — Theorem 2 over odd prime fields and ideal-membership consequence.
- [`AdditiveBases/Applications.lean`](./AdditiveBases/Applications.lean) — Theorem 1, prescribed coefficients, and Corollary 8.
- [`AdditiveBases.lean`](./AdditiveBases.lean) & [`Verify.lean`](./Verify.lean) — Root module and `#print axioms` audit for all 21 v1 theorems/lemmas.

---

## Building & Verifying

Requires Lean `v4.36.0` (managed automatically via `elan` and [`lean-toolchain`](./lean-toolchain)):

```bash
lake build
lake env lean Verify.lean
lake env lean VerifyPrimePower.lean
```

Both `Verify.lean` (21 declarations) and `VerifyPrimePower.lean` (14 declarations + 4 concrete examples) exit with code `0`, zero warnings, and depend solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
