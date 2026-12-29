# All-Threshold Reflected Pascal Cokernel Torsion, Infinite $q$-Adic Type-II Syzygy Chains, Rough-Modulus Well-Factorable Desert Phase Transitions, and Bettin--Chandee Super-Halfway Crossing

**MSC 2020:** Primary 11P32, 11N36; Secondary 11B65, 11F72, 11L07  
**Formal Verification:** 61 verified ZFC theorems across 4 modules in `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`)

---

## Abstract

We establish six self-contained theorems connecting the $p$-adic linear algebra of reflected Pascal binomial valuation matrices, the combinatorial topology of Bombieri--Friedlander--Iwaniec well-factorable divisor spectra above $X^{1/2}$, and $\mathrm{GL}(2)$ Kuznetsov / Bettin--Chandee bilinear dispersion across the $\sigma = 1/2$ barrier for fixed even integers $X$, accompanied by a standalone machine-checked formalization of all `61` constituent theorem declarations in `Lean 4 v4.15.0` (`Mathlib4 v4.15.0`).

1. **Theorem 1.1 (Reflected Pascal Binomial Kernel Equivalence & All-Threshold $\alpha \in [0, 1/2]$ Descent):** On the primality-free reflected Pascal row set $\mathcal{I}_{\mathrm{refl}}(X) = \{1 \le n < X : 2 \nmid n\} \cup \{X/3 < n < X : 4 \mid n\}$, proves exact right-kernel characterization over every abelian group at $\alpha = 1/2$ via well-founded $3$-adic progression and $4$-multiple reflection descent, all-threshold $\alpha \in [0, 1/2]$ middle-third Goldbach kernel inclusion, odd-modulus $4$-multiple row contraction descent ($p = 3$ fourfold and $p \ge 5$ smooth even contraction), and exclusion of the outer-third witness $X = 38 = 7 + 31$ (`3 * 7 < 38 < 76 < 3 * 31`).
2. **Theorem 1.2 (Prime-Power Cokernel Cyclic Torsion Factorization & Concrete Witnesses):** Proves that integer cokernel torsion $T_{\mathrm{refl},\alpha}(X)$ is finite cyclic, factors canonically for $X = 2 P^a$ through $(\mathbb{Z}/P\mathbb{Z})^\times / \langle -1, 2 \rangle$ via surjective prime-power reduction, and realizes cyclic orders `1, 2, 1, 3, 4` across $P \in \{7, 17, 23, 31, 73\}$.
3. **Theorem 1.3 (Kummer $q$-Adic Syzygy Support Rigidity & Infinite Type-II Euler Leakage Chains):** Proves symmetric Goldbach all-valuation-zero collapse, divisor-prime carry vanishing on unit rows, impossibility of singleton and weight-2 antisymmetric syzygies, weight-2 symmetric $\iff$ Goldbach equivalence, weight-4 center identity, and the **Exact Common Even-Multiplier Euler Factorization** $(1 + k p_1)(1 + k p_2) = 1 + k X = (1 + k q_1)(1 + k q_2)$ ($k \ge 2$ even), yielding an unconditional infinite $5$-adic integer Euler syzygy chain $X_m = (525 m - 1)/2$ ($m \equiv 1 \pmod 4$) anchored at the prime-row Type-II leakage witness $X_1 = 262 = 29 + 233 = 73 + 189 = 5 + 257$ (`1 + 2 * 262 = 525`, with prime-realized members tabulated in Table 2A), contrasted with the Type-I autonomous witness $X = 6142$.
4. **Theorem 1.4 (Sorted Subset-Sum Max-Gap Criterion & Sharp $2/3$ and $3/4$ Semiprime Barriers):** Proves the sorted divisor subset-sum max-gap equivalence $x_S + \Delta_{\max}(S) \le \vartheta$ for Bombieri--Friedlander--Iwaniec well-factorability, the pigeonhole binary-cascade threshold $\vartheta > 2^{r-1}/(2^r - 1)$, interpolated triple-prime cascade unlocking across $\vartheta \in (4/7, 3/5]$, and sharp $2/3$ universal and $3/4$ balanced half-scale semiprime barriers.
5. **Theorem 1.5 (Universal Rough-Modulus Well-Factorable Desert Phase Transition & Two-Chart Subset Stepping):** Proves that $\tau_0$-rough moduli above $X^{1/2}$ are never well-factorable whenever $1/2 \le \vartheta < 1/2 + \tau_0$ (forcing $r \ge 3$ factor cascades when $\tau_0 < \vartheta - 1/2$ for $\vartheta < 2/3$), together with the pure-ZFC inductive greedy subset-sum divisor dichotomy, two-chart $s \neq 2$ all-column extinction on $[0.3790, 0.5975]$, and automatic subset-sum stepping into Maynard's Proposition 5.2 triangle.
6. **Theorem 1.6 (Three-Way Cusp Duality, Modular-Inverse Well-Spacing & Bettin--Chandee Super-Halfway Crossing):** Establishes the $(\infty, 1/a_1')$ additive-reciprocity bijection and three-way $\mathrm{GL}(2)$ Kuznetsov dual spectral invariance $\mathcal{E}_{\mathrm{dual}} = 3/2 + u + \theta - (x_1 + x_2)$, deterministic $1/(2V)$ modular-inverse torus well-spacing, three-tier Buchstab polytope $10.4\times$ two-slot Row-1 contraction and `72.30%` Bezout--Kuznetsov--Weil Row-2 elimination, the **Bettin--Chandee True-Prime-Tag Super-Halfway Single-Slot Crossing** $\max(\frac{2+17\sigma}{22}, \frac{22\sigma-3}{17}) < \sigma \iff \sigma \in (2/5, 3/5)$, single-tag pigeonhole Lichtman $v$-cancellation above level $1/2$, and global concave-kink extremality of the $(1, -1, +1)$ Buchstab kernel.

---

## 1. Main Theorems and Core Algebraic Identities

### 1.1 Reflected Pascal Binomial Valuation Kernel and Cokernel Torsion (Theorems 1.1 & 1.2)

For even $X \ge 12$, $1 \le n < X$, and prime $p$, adjacent binomial coefficients satisfy $n \binom{X-1}{n} = (X - n)\binom{X-1}{n-1}$ and

$$M_{n, p}(X) := v_p\left(\binom{X - 1}{n}\right) - v_p\left(\binom{X - 1}{n - 1}\right) = v_p(X - n) - v_p(n).$$

On $\mathcal{I}_{\mathrm{refl}}(X) = \{1 \le n < X : 2 \nmid n\} \cup \{X/3 < n < X : 4 \mid n\}$ and $\mathcal{Q}_\alpha(X) = \{p \in \mathbb{P} : X^\alpha < p < X,\, p \nmid X\}$ ($\alpha \in [0, 1/2]$), well-founded $3$-adic progression descent ($\alpha = 1/2$) combined with odd-modulus $4$-multiple row contraction ($1 \le \lvert M - 4y\rvert < y$ at $p = 3$, and $1 \le \lvert M - 2q_0 r\rvert \le r - 1$ with $3 \le q_0 = \lfloor(M+r)/(2r)\rfloor \le p - 1$ at $p \ge 5$) yields for every characteristic-$0$ field $K$:

$$\ker_K\big(M_\alpha(X)\big) = \bigoplus_{\substack{X/3 < p < X/2 \\ p,\, X - p \in \mathbb{P}}} K(e_p + e_{X - p}) \qquad (\forall\, \alpha \in [0, 1/2]).$$

Over $\mathbb{Z}$, $\operatorname{coker}_{\mathbb{Z}}(M_\alpha(X)^{\mathsf{T}}) \cong \mathbb{Z}^{g_{\mathrm{mid}}(X)} \oplus T_{\mathrm{refl},\alpha}(X)$ with $T_{\mathrm{refl},\alpha}(X)$ finite cyclic, and for prime-power doubles $X = 2 P^a$ ($P$ odd prime, $a \ge 1$):

$$T_{\mathrm{refl}, 0}(2 P^a) \twoheadrightarrow (\mathbb{Z}/P\mathbb{Z})^\times / \langle -1, 2 \rangle \qquad \big(T_{\mathrm{refl}, 0}(2 P^a) \cong (\mathbb{Z}/P\mathbb{Z})^\times / \langle -1, 2 \rangle\big).$$

### 1.2 Kummer $q$-Adic Syzygies and Type-II Euler Factorization (Theorem 1.3)

On unit primes $\mathcal{P}(X) = \{p \in \mathbb{P} : p < X,\, p \nmid X\}$, weight-$1$ syzygies are impossible, weight-$2$ antisymmetric syzygies are impossible, and weight-$2$ symmetric syzygies satisfy $(X - p)(X - q) = p q \iff p + q = X$. Every weight-$4$ unit-prime syzygy with $p_1 + p_2 < X$ satisfies

$$(X - p_1)(X - p_2)(q_1 q_2) = (X - q_1)(X - q_2)(p_1 p_2) \iff \exists\, k \ge 2 \text{ even},\; (1 + k p_1)(1 + k p_2) = 1 + k X = (1 + k q_1)(1 + k q_2).$$

For every $m \ge 1$ with $m \equiv 1 \pmod 4$, $X_m = (525 m - 1)/2$ is even and the odd integers $p_{2,m} = (75 m - 1)/2$ and $q_{2,m} = (35 m - 1)/2$ unconditionally satisfy $(1 + 2\cdot 3)(1 + 2 p_{2,m}) = 1 + 2 X_m = 525 m = (1 + 2\cdot 7)(1 + 2 q_{2,m})$, anchored at $X_1 = 262 = 29 + 233 = 73 + 189 = 5 + 257$ (`1 + 2 * 262 = 525`) and yielding weight-$4$ prime-row syzygies whenever $p_{2,m}$ and $q_{2,m}$ are simultaneously prime (Table 2A).

### 1.3 Sorted Subset-Sum Max-Gap Criterion and Well-Factorable Deserts (Theorems 1.4 & 1.5)

A monotone divisor-share spectrum $0 = s_0 \le s_1 \le \dots \le s_n = x_S$ covers every factorization threshold $m \in [0, \vartheta]$ ($\vartheta \ge 0$) if and only if

$$x_S + \max_{0 \le i < n} (s_{i+1} - s_i) \le \vartheta.$$

When $n = 2^r - 1$ and $x_S > 1/2$, pigeonhole averaging forces $\vartheta > \frac{2^{r-1}}{2^r - 1}$ ($\vartheta \ge 2/3$ for all half-scale semiprimes, uniquely attained at $(1/6, 1/3)$, and $\vartheta \ge 3/4$ at $(1/4, 1/4)$). For any $\tau_0$-rough modulus above $X^{1/2}$, if $1/2 \le \vartheta < 1/2 + \tau_0$, then $m_* = \min(\frac{(\vartheta - 1/2) + \tau_0}{2}, \vartheta)$ has zero valid factorizations, forcing $\tau_0 \le \vartheta - 1/2$ and $r \ge 3$ whenever $\vartheta < 2/3$.

### 1.4 Three-Way Cusp Duality and Bettin--Chandee Super-Halfway Crossing (Theorem 1.6)

Along $a k_1 + m r d = X$ ($\sigma = u + t$), Route I ($\bmod\, r d$), Route II ($(\infty, 1/a_1')$-cusp $\bmod\, a' k_2$), and Route III (Jutila--DFI $\delta$-method) collapse identically to $\mathcal{E}_{\mathrm{dual}} = \frac{3}{2} + u + \theta - (x_1 + x_2)$. Modular inverses $V a_i - b_i \ell_i = 1$ ($2 \le \ell_1 < \ell_2 < V$) satisfy $\frac{1}{2V} < \lvert\frac{a_1}{\ell_1} - \frac{a_2}{\ell_2}\rvert < 1 - \frac{3}{2V}$, while Bettin--Chandee true-prime-tag single-slot thresholds cross $\sigma = 1/2$ smoothly:

$$\max\left(\frac{2 + 17\sigma}{22},\; \frac{22\sigma - 3}{17}\right) < \sigma \iff \frac{2}{5} < \sigma < \frac{3}{5},$$

meeting at $\sigma_* = \frac{20}{39}$ with common threshold $\frac{19}{39} < \frac{20}{39}$ (saving $\frac{1}{39}$). In the $\theta$-parametrized two-slot $\mathrm{GL}(2)$ Kuznetsov criterion $x_1 + x_2 > \frac{1}{2} + u + \theta$, specializing conditionally from Kim--Sarnak $\theta = 7/64$ (`0.693875` at $u = 0.0845$) to the Ramanujan--Petersson exponent $\theta = 0$ (`0.584500`) eliminates the additional `0.109375`-wide slab $x_1 + x_2 \in (0.584500, 0.693875]$ across Row 1 and upper Row 2 ($< 0.635400$), while leaving the symmetric five-prime interior benchmark $(0.20)^5$ ($x_1 + x_2 = 0.4000 < 0.584500$) intact.

---

## 2. Deterministic Numerical Benchmark Tables

### Table 1: Reflected Pascal Right-Kernel Invariance and Cokernel Torsion ($7 \le P \le 97$, $X = 2P$)

| $P$ | $X = 2P$ | $\dim\ker_\alpha$ ($\alpha = 0, \frac{1}{4}, \frac{1}{3}, \frac{1}{2}$) | $\operatorname{ord}_P(2)$ | $\lvert\langle -1, 2\rangle\rvert$ | $\lvert T_{\mathrm{refl},0}(2P)\rvert$ |
| ---: | ---: | :---: | ---: | ---: | ---: |
| 7 | 14 | 0, 0, 0, 0 | 3 | 6 | 1 |
| 11 | 22 | 0, 0, 0, 0 | 10 | 10 | 1 |
| 13 | 26 | 0, 0, 0, 0 | 12 | 12 | 1 |
| 17 | 34 | 0, 0, 0, 0 | 8 | 8 | 2 |
| 19 | 38 | 0, 0, 0, 0 | 18 | 18 | 1 |
| 23 | 46 | 1, 1, 1, 1 | 11 | 22 | 1 |
| 29 | 58 | 0, 0, 0, 0 | 28 | 28 | 1 |
| 31 | 62 | 0, 0, 0, 0 | 5 | 10 | 3 |
| 37 | 74 | 1, 1, 1, 1 | 36 | 36 | 1 |
| 41 | 82 | 1, 1, 1, 1 | 20 | 20 | 2 |
| 43 | 86 | 0, 0, 0, 0 | 14 | 14 | 3 |
| 47 | 94 | 1, 1, 1, 1 | 23 | 46 | 1 |
| 53 | 106 | 1, 1, 1, 1 | 52 | 52 | 1 |
| 59 | 118 | 1, 1, 1, 1 | 58 | 58 | 1 |
| 61 | 122 | 1, 1, 1, 1 | 60 | 60 | 1 |
| 67 | 134 | 1, 1, 1, 1 | 66 | 66 | 1 |
| 71 | 142 | 2, 2, 2, 2 | 35 | 70 | 1 |
| 73 | 146 | 1, 1, 1, 1 | 9 | 18 | 4 |
| 79 | 158 | 1, 1, 1, 1 | 39 | 78 | 1 |
| 83 | 166 | 1, 1, 1, 1 | 82 | 82 | 1 |
| 89 | 178 | 1, 1, 1, 1 | 11 | 22 | 4 |
| 97 | 194 | 1, 1, 1, 1 | 48 | 48 | 2 |

### Table 2A: Prime-Realized Members of the Type-II Euler Syzygy Chain Anchored at $X_1 = 262$ ($k = 2$, $1 + 2 X_m = 525 m$)

| $m$ | $X_m$ | $(p_1, p_{2,m})$ | $(q_1, q_{2,m})$ | $1 + 2 X_m$ | $5$-Adic Leakage |
| ---: | ---: | :---: | :---: | ---: | :---: |
| 1 | 262 | (3, 37) | (7, 17) | 525 | 2 = 2 |
| 9 | 2,362 | (3, 337) | (7, 157) | 4,725 | 2 = 2 |
| 13 | 3,412 | (3, 487) | (7, 227) | 6,825 | 2 = 2 |
| 21 | 5,512 | (3, 787) | (7, 367) | 11,025 | 2 = 2 |
| 33 | 8,662 | (3, 1237) | (7, 577) | 17,325 | 2 = 2 |
| 57 | 14,962 | (3, 2137) | (7, 997) | 29,925 | 2 = 2 |
| 85 | 22,312 | (3, 3187) | (7, 1487) | 44,625 | 3 = 3 |
| 97 | 25,462 | (3, 3637) | (7, 1697) | 50,925 | 2 = 2 |
| 153 | 40,162 | (3, 5737) | (7, 2677) | 80,325 | 2 = 2 |
| 169 | 44,362 | (3, 6337) | (7, 2957) | 88,725 | 2 = 2 |

### Table 2B: Rough-Modulus Well-Factorable Desert Census Across $\tau_0 \in [0.05, 0.25]$

| $\tau_0$ | $V_2^{\mathrm{WF}}(\tau_0; \vartheta)$ | $V_3^{\mathrm{WF}}(\tau_0; 7/12)$ | $V_3^{\mathrm{WF}}(\tau_0; 153/256)$ | $V_3^{\mathrm{WF}}(\tau_0; 3/5)$ |
| ---: | ---: | ---: | ---: | ---: |
| 0.05 | 0.000000 | 0.000489 | 0.004957 | 0.006345 |
| 0.06 | 0.000000 | 0.000489 | 0.004883 | 0.006214 |
| 0.07 | 0.000000 | 0.000439 | 0.004238 | 0.005397 |
| 0.08 | 0.000000 | 0.000060 | 0.002570 | 0.003465 |
| 0.09 | 0.000000 | 0.000000 | 0.000635 | 0.001121 |
| 0.10 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| 0.12 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| 0.14 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| 0.18 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| 0.25 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |

### Table 3: Three-Way Cusp Duality and Bettin--Chandee Super-Halfway Crossing ($\sigma \in [0.42, 0.58]$)

| $\sigma$ | $\mathcal{E}_{\mathrm{dual}}$ | Dual Err | $B_1(\sigma) = \frac{2 + 17\sigma}{22}$ | $B_2(\sigma) = \frac{22\sigma - 3}{17}$ | $B_{\max}(\sigma)$ | Saving $\sigma - B_{\max}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0.420000 | 0.993875 | 2.2e-16 | 0.415455 | 0.367059 | 0.415455 | 0.004545 |
| 0.440000 | 0.993875 | 2.2e-16 | 0.430909 | 0.392941 | 0.430909 | 0.009091 |
| 0.460000 | 0.993875 | 0.0e+00 | 0.446364 | 0.418824 | 0.446364 | 0.013636 |
| 0.480000 | 0.993875 | 0.0e+00 | 0.461818 | 0.444706 | 0.461818 | 0.018182 |
| 0.500000 | 0.993875 | 0.0e+00 | 0.477273 | 0.470588 | 0.477273 | 0.022727 |
| 0.511000 | 0.993875 | 0.0e+00 | 0.485773 | 0.484824 | 0.485773 | 0.025227 |
| 0.512821 | 0.993875 | 0.0e+00 | 0.487179 | 0.487179 | 0.487179 | 0.025641 |
| 0.540000 | 0.993875 | 0.0e+00 | 0.508182 | 0.522353 | 0.522353 | 0.017647 |
| 0.556000 | 0.993875 | 0.0e+00 | 0.520545 | 0.543059 | 0.543059 | 0.012941 |
| 0.580000 | 0.993875 | 0.0e+00 | 0.539091 | 0.574118 | 0.574118 | 0.005882 |
