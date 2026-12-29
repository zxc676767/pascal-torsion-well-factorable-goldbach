# All-Threshold Reflected Pascal Cokernel Torsion, Infinite `q`-Adic Type-II Syzygy Chains, Rough-Modulus Well-Factorable Desert Phase Transitions, and Bettin--Chandee Super-Halfway Crossing (Lean 4 Formalization)

Complete `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) machine-checked formal verification (`61` pure-ZFC theorem declarations across `4` standalone modules: `15 + 15 + 15 + 16`), self-contained `amsart` LaTeX and Markdown manuscripts, and deterministic C++20 / PowerShell numerical reproduction suite for:

> **All-Threshold Reflected Pascal Cokernel Torsion, Infinite $q$-Adic Type-II Syzygy Chains, Rough-Modulus Well-Factorable Desert Phase Transitions, and Bettin--Chandee Super-Halfway Crossing**

## Repository Layout

- `paper/pascal_torsion_well_factorable_goldbach.tex`: Self-contained anonymous-preprint `amsart` 11pt LaTeX manuscript (pure 7-bit ASCII) establishing **Theorems 1.1--1.6**, Foundational Transparency and Ramanujan--Petersson ($\theta = 0$) Specialization Remarks (**Remarks 1.7--1.8**), and **Tables 1--3**.
- `paper/pascal_torsion_well_factorable_goldbach.md`: Clean Markdown version of the manuscript and benchmark tables for browser and GitHub reading.
- `GoldbachZfcReduction/Paper12PascalKernelDescentAndTorsionQuotient.lean`: Complete unconditional ZFC proofs of **Theorem 1.1** (`8` theorems) and **Theorem 1.2** (`7` theorems) (`15` verified theorem declarations):
  - **Theorem 1.1 (Reflected Pascal Binomial Kernel Equivalence & All-Threshold Descent)**: Adjacent binomial valuation jump $M_{n,r}(X) = v_r(X - n) - v_r(n)$, reflection symmetry equivalence, well-founded $3$-adic progression + $4$-multiple reflection strong descent, bidirectional matrix kernel characterization `paper12_thm1_1_pascal_refl_binomial_matrix_kernel_iff`, all-threshold $\alpha \in [0, 1/2]$ middle-third Goldbach kernel inclusion, odd-modulus $4$-multiple row fold/doubling invariance and $p = 3$ fourfold / $p \ge 5$ smooth even contraction steps, and the outer-third Goldbach exclusion witness $X = 38 = 7 + 31$ (`3 * 7 < 38 < 76 < 3 * 31`).
  - **Theorem 1.2 (Prime-Power Cokernel Cyclic Torsion Factorization & Witnesses)**: Universal factorization of characters vanishing on $\{-1, 2\}$ through $(\mathbb{Z}/P\mathbb{Z})^\times / \langle -1, 2 \rangle$, surjective prime-power reduction $(\mathbb{Z}/P^a\mathbb{Z})^\times / \langle -1, 2 \rangle \twoheadrightarrow (\mathbb{Z}/P\mathbb{Z})^\times / \langle -1, 2 \rangle$, Lagrange order divisibility and torsion annihilation, non-Wieferich Hensel lift benchmarks, and concrete cyclic torsion quotient witnesses at $P \in \{7, 17, 23, 31, 73\}$ realizing orders `1, 2, 1, 3, 4`.
- `GoldbachZfcReduction/Paper12KummerSyzygiesAndType2EulerChains.lean`: Complete unconditional ZFC proofs of **Theorem 1.3** (`15` verified theorem declarations):
  - **Theorem 1.3 (Kummer `q`-Adic Syzygy Support Rigidity & Infinite Type-II Euler Chains)**: Symmetric Goldbach all-valuation-zero collapse, divisor-prime unit-row carry vanishing, impossibility of singleton and weight-2 antisymmetric syzygies, weight-2 symmetric $\iff$ Goldbach equivalence, weight-4 syzygy center identity, reciprocal 2-cycle $\iff$ even-multiplier Euler product, **Exact Common Even-Multiplier Euler Factorization** $(1 + k p_1)(1 + k p_2) = 1 + k X = (1 + k q_1)(1 + k q_2)$ ($k \ge 2$ even), Bezout power-collision exclusion, Euler 4-factor residue parametrization, unconditional infinite $5$-adic integer Euler syzygy chain $X_m = (525 m - 1)/2$ ($m \equiv 1 \pmod 4$) anchored at the prime-row Type-II witness $X_1 = 262$ (with prime-realized members verified in C++20), first/second $q$-adic Newton moment congruences, and concrete Type-II $X = 262 = 29 + 233 = 73 + 189 = 5 + 257$ (`1 + 2 * 262 = 525`) vs Type-I $X = 6142$ and $k = 4$ $X = 866$ witnesses.
- `GoldbachZfcReduction/Paper12WellFactorableDesertAndSubsetSumGap.lean`: Complete unconditional ZFC proofs of **Theorem 1.4** (`8` theorems) and **Theorem 1.5** (`7` theorems) (`15` verified theorem declarations):
  - **Theorem 1.4 (Sorted Subset-Sum Max-Gap Criterion & Semiprime Barriers)**: Universal sorted divisor subset-sum max-gap criterion $x_S + \Delta_{\max}(S) \le \vartheta$ for Bombieri--Friedlander--Iwaniec well-factorability, monotone spectrum pigeonhole lower bound $\vartheta > (n + 1)/(2n)$, binary-cascade thresholds $2^{r-1}/(2^r - 1)$, interpolated triple-prime cascade $(u, 2u, x_3)$ unlocking $r = 3$, and sharp $2/3$ universal and $3/4$ balanced half-scale semiprime barriers.
  - **Theorem 1.5 (Universal Rough-Modulus Well-Factorable Desert Phase Transition & Subset Stepping)**: Universal rough-modulus desert above level $1/2$ whenever $\vartheta < 1/2 + \tau_0$ (forcing $\tau_0 \le \vartheta - 1/2$ and $r \ge 3$ cascades for $\vartheta < 2/3$), inductive greedy subset-sum divisor dichotomy, step-across-window sublist theorem, single-chart $s = 4$ micro-window pinch, two-chart $s \neq 2$ all-column extinction on $[0.3790, 0.5975]$, and automatic subset-sum stepping into Maynard's Proposition 5.2 triangle.
- `GoldbachZfcReduction/Paper12ThreeWayCuspDualityAndBettinChandeeCrossing.lean`: Complete unconditional ZFC proofs of **Theorem 1.6** and **Remark 1.8** (`16` verified theorem declarations):
  - **Theorem 1.6 (Three-Way Cusp Duality, Torus Well-Spacing & Bettin--Chandee Super-Halfway Crossing)**: $(\infty, 1/a_1')$ additive-reciprocity bijection and three-way $\mathrm{GL}(2)$ Kuznetsov dual spectral invariance $\frac{3}{2} + u + \theta - (x_1 + x_2)$, deterministic $1/(2V)$ modular-inverse reciprocity torus well-spacing, three-tier Buchstab polytope $10.4\times$ two-slot Row-1 contraction, Row-2 algebraic isolation, two-slot Bezout--Kuznetsov--Weil Fourier--Motzkin Row-2 dispersion (`72.30%` elimination), **Bettin--Chandee True-Prime-Tag Super-Halfway Single-Slot Crossing** $\max(\frac{2+17\sigma}{22}, \frac{22\sigma-3}{17}) < \sigma \iff \sigma \in (2/5, 3/5)$ (crossing at $\sigma_* = 20/39$ with value $19/39$), short-divisor rough blindness + hybrid `+2` double-tag cancellation, $x_1 > 1/3 + 2u$ sieve-budget dichotomy, single-tag pigeonhole Lichtman $v$-cancellation above $1/2$, adaptive double-tag Lichtman + heterogeneous rough cancellation, and concave kink extremality of the $(1, -1, +1)$ Buchstab kernel. Also certifies the $\theta$-parametrized two-slot $\mathrm{GL}(2)$ Kuznetsov threshold $x_1 + x_2 > \frac{1}{2} + u + \theta$ contrasting unconditional Kim--Sarnak $\theta = 7/64$ (`0.693875` on $u \le 0.0845$) with the conditional Ramanujan--Petersson ($\theta = 0$) specialization (`0.584500`, eliminating the additional `0.109375`-wide slab $(0.584500, 0.693875]$ including upper Row 2 $< 0.635400$ while leaving the symmetric interior benchmark $(0.20)^5$ at $x_1 + x_2 = 0.4000$ intact).
- `GoldbachZfcReduction.lean`: Root library entry point importing all four Paper 12 modules.
- `VerifyPaper12Axioms.lean`: Kernel `#print axioms` audit across all `61` verified theorem declarations (`{propext, Classical.choice, Quot.sound}` only; zero `sorryAx`, zero custom axioms, zero `opaque`, zero `native_decide`).
- `scripts/reproduce_tables.ps1`: Standalone C++20 (`g++ -std=c++20 -O2`) and PowerShell numerical reproduction of Tables 1--3 and static repository audit suite.

## Foundational Transparency Summary

| Paper Result | Lean 4 Module (`GoldbachZfcReduction.*`) | Prefix | Count | Foundational & Semantic Scope |
| :--- | :--- | :--- | ---: | :--- |
| Theorem 1.1 | `Paper12PascalKernelDescentAndTorsionQuotient.lean` | `paper12_thm1_1_*` | `8` | `100%` Pure ZFC (full bidirectional matrix kernel equivalence at $\alpha = 1/2$, all-$\alpha$ middle-third Goldbach inclusion, $4$-row fold & $p = 3 / p \ge 5$ contraction steps, $X = 38$ witness) |
| Theorem 1.2 | `Paper12PascalKernelDescentAndTorsionQuotient.lean` | `paper12_thm1_2_*` | `7` | `100%` Pure ZFC (`ZMod` unit-group quotient factorization $(\mathbb{Z}/P\mathbb{Z})^\times / \langle -1, 2 \rangle$, prime-power surjection & cyclic order witnesses; integer SNF & prime-power/composite nullities verified in C++20) |
| Theorem 1.3 | `Paper12KummerSyzygiesAndType2EulerChains.lean` | `paper12_thm1_3_*` | `15` | `100%` Pure ZFC (native `padicValNat`, weight-`2` & weight-`4` common-`k` Euler factorization, infinite `m % 4 = 1` integer chain & concrete prime witnesses) |
| Theorem 1.4 | `Paper12WellFactorableDesertAndSubsetSumGap.lean` | `paper12_thm1_4_*` | `8` | `100%` Pure ZFC (universal sorted subset-sum max-gap criterion, binary-cascade thresholds & sharp `2/3`, `3/4` semiprime barriers) |
| Theorem 1.5 | `Paper12WellFactorableDesertAndSubsetSumGap.lean` | `paper12_thm1_5_*` | `7` | `100%` Pure ZFC (rough-modulus desert phase transition, inductive `List.Sublist` greedy stepping & Maynard Prop. 5.2 subset-sum polyhedra) |
| Theorem 1.6 & Remark 1.8 | `Paper12ThreeWayCuspDualityAndBettinChandeeCrossing.lean` | `paper12_thm1_6_*` | `16` | `100%` Pure ZFC (exact $1/(2V)$ modular-inverse torus well-spacing, concave kink extremality, and Kuznetsov / Kim--Sarnak / $\theta = 0$ Ramanujan--Petersson / Bettin--Chandee / Lichtman exponent-polyhedron certificates per Remarks 1.7--1.8) |

## Building and Verifying Locally

Requires `elan` (`leanprover/lean4:v4.15.0` is selected automatically via `lean-toolchain`):

```bash
lake exe cache get
lake build
lake env lean -DautoImplicit=false VerifyPaper12Axioms.lean
```

To reproduce all numerical tables (`Tables 1--3`) and static manuscript/Lean audits via C++20 (`g++ -std=c++20 -O2`) on Windows PowerShell:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\reproduce_tables.ps1
```
