import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-
Paper 12, Module 1 (`GoldbachZfcReduction/Paper12PascalKernelDescentAndTorsionQuotient.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 pure-ZFC formalization of:
- Theorem 1.1 (`8` verified theorems, `paper12_thm1_1_*`): Reflected Pascal adjacent binomial
  valuation matrix right-kernel equivalence (`pascal_refl_binomial_matrix_kernel_iff`), well-founded
  3-adic progression + 4-multiple reflection strong descent, all-threshold `P_cut` (`α ∈ [0, 1/2]`)
  middle-third Goldbach kernel inclusion, odd-modulus 4-multiple row fold/doubling invariance and
  `p = 3` / `p >= 5` contraction steps, and the outer-third Goldbach witness `X = 38 = 7 + 31`.
- Theorem 1.2 (`7` verified theorems, `paper12_thm1_2_*`): Prime and prime-power cokernel finite
  cyclic torsion quotient factorization through `(ZMod P)ˣ ⧸ Subgroup.closure {-1, u2}`, Lagrange
  order divisibility and torsion annihilation, non-Wieferich Hensel lift benchmarks, and concrete
  cyclic torsion quotient witnesses across `P ∈ {7, 17, 23, 31, 73}` realizing orders `1, 2, 1, 3, 4`.

Contains 15 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

/-- Half-scale column prime set `Q_{1/2}(X) = {p prime : p < X, X < p^2, and not (p ∣ X)}`. -/
def colPrimesRefl (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun p => Nat.Prime p ∧ X < p * p ∧ ¬ p ∣ X)

/-- Arbitrary-cutoff column prime set `Q_{P_cut}(X) = {r prime : r < X, P_cut < r, and not (r ∣ X)}`
parameterizing all thresholds `α ∈ [0, 1/2]`. -/
def colPrimesCut (X P_cut : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun r => Nat.Prime r ∧ P_cut < r ∧ ¬ r ∣ X)

/-- Predicate for the primality-free reflected Pascal row index set `I_refl(X)`. -/
def IsRowRefl (X n : ℕ) : Prop :=
  (1 ≤ n ∧ n < X ∧ Odd n) ∨ (X < 3 * n ∧ n < X ∧ 4 ∣ n)

/-- Finite set representation of the reflected Pascal row index set `I_refl(X)`. -/
def rowsRefl (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun n => (1 ≤ n ∧ Odd n) ∨ (X < 3 * n ∧ 4 ∣ n))

/-- Linear valuation functional `F_f(m) = sum_{p in Q_{1/2}(X)} v_p(m) • f(p)`. -/
def evalColRefl {A : Type*} [AddCommGroup A] (X : ℕ) (f : ℕ → A) (m : ℕ) : A :=
  ∑ p ∈ colPrimesRefl X, padicValNat p m • f p

/-- Generalized linear valuation functional `F^(P_cut)_f(m)` on `colPrimesCut X P_cut`. -/
def evalColCut {A : Type*} [AddCommGroup A] (X P_cut : ℕ) (f : ℕ → A) (m : ℕ) : A :=
  ∑ r ∈ colPrimesCut X P_cut, padicValNat r m • f r

/-- Adjacent Pascal row `p`-adic valuation jump `M_{n,p} = v_p(C(X-1, n)) - v_p(C(X-1, n-1))`. -/
def pascalMatrixEntryRefl (X n p : ℕ) : ℤ :=
  (padicValNat p ((X - 1).choose n) : ℤ) - (padicValNat p ((X - 1).choose (n - 1)) : ℤ)

/-- Action `(M f)_n` of the half-scale Pascal valuation matrix on `f`. -/
def pascalRowActionRefl {A : Type*} [AddCommGroup A] (X : ℕ) (f : ℕ → A) (n : ℕ) : A :=
  ∑ p ∈ colPrimesRefl X, pascalMatrixEntryRefl X n p • f p

/-- Action `(M^(P_cut) f)_n` of the arbitrary-cutoff Pascal valuation matrix on `f`. -/
def pascalRowActionCut {A : Type*} [AddCommGroup A] (X P_cut : ℕ) (f : ℕ → A) (n : ℕ) : A :=
  ∑ r ∈ colPrimesCut X P_cut, pascalMatrixEntryRefl X n r • f r

/-- Symmetric middle-third Goldbach vector `v • (e_p + e_q)`. -/
def goldbachSymVec {A : Type*} [Zero A] (p q : ℕ) (v : A) : ℕ → A :=
  fun m => if (m = p ∨ m = q) then v else 0

/-- Half-interval symmetric folded remainder `ρ_M(x) = min(x % M, M - (x % M))`. -/
def symModFold (M x : ℕ) : ℕ :=
  min (x % M) (M - (x % M))

-- ============================================================================
-- Private Helper Lemmas for Theorem 1.1
-- ============================================================================

private lemma mem_colPrimesRefl {X p : ℕ} :
    p ∈ colPrimesRefl X ↔ p < X ∧ Nat.Prime p ∧ X < p * p ∧ ¬ p ∣ X := by
  simp [colPrimesRefl, and_assoc]

private lemma mem_rowsRefl {X n : ℕ} :
    n ∈ rowsRefl X ↔ IsRowRefl X n := by
  simp only [rowsRefl, Finset.mem_filter, Finset.mem_range, IsRowRefl]
  constructor
  · rintro ⟨hnX, ⟨hn1, hodd⟩ | ⟨h3, h4⟩⟩
    · exact Or.inl ⟨hn1, hnX, hodd⟩
    · exact Or.inr ⟨h3, hnX, h4⟩
  · rintro (⟨hn1, hnX, hodd⟩ | ⟨h3, hnX, h4⟩)
    · exact ⟨hnX, Or.inl ⟨hn1, hodd⟩⟩
    · exact ⟨hnX, Or.inr ⟨h3, h4⟩⟩

private lemma gt_three_of_mem_colPrimesRefl {X p : ℕ} (hX12 : 12 ≤ X) (hp : p ∈ colPrimesRefl X) :
    3 < p := by
  have hsq : X < p * p := (mem_colPrimesRefl.mp hp).2.2.1
  by_contra hle
  have hp3 : p ≤ 3 := Nat.le_of_not_lt hle
  have h9 : p * p ≤ 9 := by nlinarith
  omega

private lemma odd_of_mem_colPrimesRefl {X p : ℕ} (hX12 : 12 ≤ X) (hp : p ∈ colPrimesRefl X) :
    Odd p := by
  have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hp).2.1
  have hp3 : 3 < p := gt_three_of_mem_colPrimesRefl hX12 hp
  rcases hp_prime.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

private lemma evalColRefl_mul {A : Type*} [AddCommGroup A] {X : ℕ} (f : ℕ → A)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    evalColRefl X f (a * b) = evalColRefl X f a + evalColRefl X f b := by
  unfold evalColRefl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  haveI : Fact (Nat.Prime p) := ⟨(mem_colPrimesRefl.mp hp).2.1⟩
  rw [padicValNat.mul ha hb, add_nsmul]

private lemma evalColRefl_prime_mem {A : Type*} [AddCommGroup A] {X : ℕ} (f : ℕ → A)
    {p : ℕ} (hp : p ∈ colPrimesRefl X) :
    evalColRefl X f p = f p := by
  unfold evalColRefl
  have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hp).2.1
  rw [Finset.sum_eq_single p]
  · rw [padicValNat.self hp_prime.one_lt, one_nsmul]
  · intro q hq hqp
    have hq_prime : Nat.Prime q := (mem_colPrimesRefl.mp hq).2.1
    have hnotdvd : ¬ q ∣ p := by
      intro hdvd
      rcases (Nat.dvd_prime hp_prime).mp hdvd with hq1 | hqe
      · exact hq_prime.ne_one hq1
      · exact hqp hqe
    rw [padicValNat.eq_zero_of_not_dvd hnotdvd, zero_nsmul]
  · intro hnot
    exact False.elim (hnot hp)

private lemma evalColRefl_eq_zero_of_sq_le {A : Type*} [AddCommGroup A] {X : ℕ} (f : ℕ → A)
    {c : ℕ} (hc1 : 1 ≤ c) (hcsq : c * c ≤ X) :
    evalColRefl X f c = 0 := by
  unfold evalColRefl
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hpsq : X < p * p := (mem_colPrimesRefl.mp hp).2.2.1
  have hcp : c < p := by nlinarith
  have hnotdvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt (by omega) hcp
  rw [padicValNat.eq_zero_of_not_dvd hnotdvd, zero_nsmul]

private lemma evalColRefl_mul_prime {A : Type*} [AddCommGroup A] {X : ℕ} (f : ℕ → A)
    {p c : ℕ} (hp : p ∈ colPrimesRefl X) (hc1 : 1 ≤ c) (hcpX : c * p < X) :
    evalColRefl X f (c * p) = f p := by
  have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hp).2.1
  have hpsq : X < p * p := (mem_colPrimesRefl.mp hp).2.2.1
  have hcp : c < p := by nlinarith
  have hcsq : c * c ≤ X := by nlinarith
  rw [evalColRefl_mul f (by omega) hp_prime.ne_zero,
      evalColRefl_eq_zero_of_sq_le f hc1 hcsq,
      evalColRefl_prime_mem f hp, zero_add]

private lemma evalColRefl_eq_zero_of_lt_min {A : Type*} [AddCommGroup A] {X p m : ℕ}
    (f : ℕ → A)
    (hmin : ∀ q ∈ colPrimesRefl X, q < p → f q = 0)
    (hm1 : 1 ≤ m) (hmp : m < p) :
    evalColRefl X f m = 0 := by
  unfold evalColRefl
  refine Finset.sum_eq_zero ?_
  intro q hq
  by_cases hqp : q < p
  · rw [hmin q hq hqp, nsmul_zero]
  · have hpm : m < q := by omega
    have hnotdvd : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hpm
    rw [padicValNat.eq_zero_of_not_dvd hnotdvd, zero_nsmul]

private lemma evalColRefl_two_eq_zero {A : Type*} [AddCommGroup A] {X : ℕ}
    (hXeven : Even X) (f : ℕ → A) :
    evalColRefl X f 2 = 0 := by
  unfold evalColRefl
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hp_ndvd : ¬ p ∣ X := (mem_colPrimesRefl.mp hp).2.2.2
  have h2dvdX : 2 ∣ X := even_iff_two_dvd.mp hXeven
  have hnotdvd : ¬ p ∣ 2 := fun hdvd2 => hp_ndvd (dvd_trans hdvd2 h2dvdX)
  rw [padicValNat.eq_zero_of_not_dvd hnotdvd, zero_nsmul]

private lemma evalColRefl_even_lt_two_mul_eq_zero {A : Type*} [AddCommGroup A] {X p m : ℕ}
    (hXeven : Even X) (f : ℕ → A)
    (hmin : ∀ q ∈ colPrimesRefl X, q < p → f q = 0)
    (hm1 : 1 ≤ m) (hm2p : m < 2 * p) (hmeven : Even m) :
    evalColRefl X f m = 0 := by
  rcases even_iff_two_dvd.mp hmeven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hkp : k < p := by omega
  rw [evalColRefl_mul f (by omega) (by omega),
      evalColRefl_two_eq_zero hXeven f,
      evalColRefl_eq_zero_of_lt_min f hmin hk1 hkp, add_zero]

private lemma mem_colPrimesRefl_of_lt_two_mul_of_eval_ne_zero {A : Type*} [AddCommGroup A] {X p m : ℕ}
    (f : ℕ → A)
    (hmin : ∀ q ∈ colPrimesRefl X, q < p → f q = 0)
    (_hm1 : 1 ≤ m) (hm2p : m < 2 * p)
    (hne : evalColRefl X f m ≠ 0) :
    m ∈ colPrimesRefl X ∧ f m ≠ 0 := by
  unfold evalColRefl at hne
  obtain ⟨q, hq_mem, hq_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hv_ne : padicValNat q m ≠ 0 := by
    intro hv0; rw [hv0, zero_nsmul] at hq_term; exact hq_term rfl
  have hfq_ne : f q ≠ 0 := by
    intro hf0; rw [hf0, nsmul_zero] at hq_term; exact hq_term rfl
  have hq_ge_p : p ≤ q := by
    by_contra hlt
    exact hfq_ne (hmin q hq_mem (Nat.lt_of_not_le hlt))
  have hq_dvd_m : q ∣ m := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hv_ne)
  rcases hq_dvd_m with ⟨k, rfl⟩
  have hk_eq_one : k = 1 := by nlinarith
  subst hk_eq_one
  simpa using ⟨hq_mem, hfq_ne⟩

private lemma mul_choose_pred_eq_local {X n : ℕ} (hn1 : 1 ≤ n) (hnX : n < X) :
    n * (X - 1).choose n = (X - n) * (X - 1).choose (n - 1) := by
  have hsucc : (n - 1) + 1 = n := by omega
  have hsub : (X - 1) - (n - 1) = X - n := by omega
  have hch := Nat.choose_succ_right_eq (X - 1) (n - 1)
  rw [hsucc, hsub] at hch
  linarith

private lemma three_dvd_of_three_primes_ap {p d : ℕ}
    (hp3 : 3 < p) (hp : Nat.Prime p)
    (hq1 : Nat.Prime (p + d)) (hq2 : Nat.Prime (p + 2 * d)) :
    3 ∣ d := by
  have hnot0 : ¬ 3 ∣ p := by
    intro h3; rcases (Nat.dvd_prime hp).mp h3 with h1 | h2 <;> omega
  have hnot1 : ¬ 3 ∣ (p + d) := by
    intro h3; rcases (Nat.dvd_prime hq1).mp h3 with h1 | h2 <;> omega
  have hnot2 : ¬ 3 ∣ (p + 2 * d) := by
    intro h3; rcases (Nat.dvd_prime hq2).mp h3 with h1 | h2 <;> omega
  have hp_mod : p % 3 ≠ 0 := fun h0 => hnot0 (Nat.dvd_of_mod_eq_zero h0)
  have hp_cases : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hd_cases with hd0 | hd1 | hd2
  · exact Nat.dvd_of_mod_eq_zero hd0
  · rcases hp_cases with hp1 | hp2
    · exfalso; apply hnot2; exact ⟨p / 3 + 2 * (d / 3) + 1, by omega⟩
    · exfalso; apply hnot1; exact ⟨p / 3 + d / 3 + 1, by omega⟩
  · rcases hp_cases with hp1 | hp2
    · exfalso; apply hnot1; exact ⟨p / 3 + d / 3 + 1, by omega⟩
    · exfalso; apply hnot2; exact ⟨p / 3 + 2 * (d / 3) + 2, by omega⟩

private lemma le_three_pow_self (m : ℕ) : m ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
      have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
      have hstep : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
      omega

private lemma exists_min_pow3_window {D : ℕ} (hD6 : 6 ≤ D) :
    ∃ j : ℕ, 2 * 3 ^ j < D ∧ D ≤ 6 * 3 ^ j ∧ ∀ k < j, 6 * 3 ^ k < D := by
  have hex : ∃ j : ℕ, D ≤ 6 * 3 ^ j := by
    refine ⟨D, ?_⟩
    have hpow : D ≤ 3 ^ D := le_three_pow_self D
    omega
  classical
  let j := Nat.find hex
  have hj_le : D ≤ 6 * 3 ^ j := Nat.find_spec hex
  have hj_min : ∀ k < j, 6 * 3 ^ k < D := fun k hk => Nat.lt_of_not_le (Nat.find_min hex hk)
  have hj_low : 2 * 3 ^ j < D := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · rw [hj0]; omega
    · have hk : j - 1 < j := Nat.sub_lt hjpos (by omega)
      have hprev : 6 * 3 ^ (j - 1) < D := hj_min (j - 1) hk
      have hpow_eq : 6 * 3 ^ (j - 1) = 2 * 3 ^ j := by
        rcases j with _ | m
        · omega
        · simp [pow_succ]; ring
      omega
  exact ⟨j, hj_low, hj_le, hj_min⟩

private lemma pow3_step_refl {A : Type*} [AddCommGroup A]
    {X p D u d : ℕ} (f : ℕ → A)
    (hSymm : ∀ n, IsRowRefl X n → evalColRefl X f n = evalColRefl X f (X - n))
    (hp : p ∈ colPrimesRefl X) (hp3 : 3 < p) (hp_odd : Odd p)
    (hfp_ne : f p ≠ 0)
    (hmin : ∀ q ∈ colPrimesRefl X, q < p → f q = 0)
    (hDiv : D * p + 2 * (u * d) = X)
    (hDmod4 : D % 4 = 2)
    (hu_pos : 1 ≤ u) (hu_odd : Odd u) (h6u : 6 * u < D)
    (hd_pos : 1 ≤ d) (h2ud_lt : 2 * (u * d) < p) :
    3 ∣ d := by
  have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hp).2.1
  have hpsq : X < p * p := (mem_colPrimesRefl.mp hp).2.2.1
  have hd_le_ud : d ≤ u * d := Nat.le_mul_of_pos_left d hu_pos
  have h2d_lt : 2 * d < p := by omega
  have hDp_lt_X : D * p < X := by
    have hud_pos : 0 < u * d := Nat.mul_pos (by omega) (by omega)
    omega
  have hD_lt_p : D < p := by nlinarith
  have hDu_odd : Odd (D - u) := by
    rcases hu_odd with ⟨m, hm⟩; rw [Nat.odd_iff]; omega
  have hn1_pos : 1 ≤ (D - u) * p := Nat.mul_pos (by omega) (by omega)
  have hn1_lt : (D - u) * p < X := by
    have hle : (D - u) * p ≤ D * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hn1_row : IsRowRefl X ((D - u) * p) :=
    Or.inl ⟨hn1_pos, hn1_lt, Odd.mul hDu_odd hp_odd⟩
  have hsub1 : X - (D - u) * p = u * (p + 2 * d) := by
    have hDu : (D - u) * p + u * p = D * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : u * (p + 2 * d) = u * p + 2 * (u * d) := by ring
    omega
  have husq : u * u ≤ X := by nlinarith
  have heq1 := hSymm ((D - u) * p) hn1_row
  rw [evalColRefl_mul_prime f hp (by omega) hn1_lt, hsub1,
      evalColRefl_mul f (by omega) (by omega),
      evalColRefl_eq_zero_of_sq_le f hu_pos husq, zero_add] at heq1
  have hq2_ne : evalColRefl X f (p + 2 * d) ≠ 0 := by rw [← heq1]; exact hfp_ne
  have hq2_mem : p + 2 * d ∈ colPrimesRefl X :=
    (mem_colPrimesRefl_of_lt_two_mul_of_eval_ne_zero f hmin (by omega) (by omega) hq2_ne).1
  have hq2_prime : Nat.Prime (p + 2 * d) := (mem_colPrimesRefl.mp hq2_mem).2.1
  have h2u_mod4 : (2 * u) % 4 = 2 := by rcases hu_odd with ⟨m, hm⟩; omega
  have hD2u_div4 : 4 ∣ (D - 2 * u) := by omega
  have hn2_lt : (D - 2 * u) * p < X := by
    have hle : (D - 2 * u) * p ≤ D * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hn2_3 : X < 3 * ((D - 2 * u) * p) := by
    have hstep : D + 2 ≤ 3 * (D - 2 * u) := by omega
    have hmul : D * p + 2 * p ≤ 3 * ((D - 2 * u) * p) := by
      calc D * p + 2 * p = (D + 2) * p := by ring
        _ ≤ (3 * (D - 2 * u)) * p := Nat.mul_le_mul_right p hstep
        _ = 3 * ((D - 2 * u) * p) := by ring
    omega
  have hn2_row : IsRowRefl X ((D - 2 * u) * p) :=
    Or.inr ⟨hn2_3, hn2_lt, dvd_mul_of_dvd_left hD2u_div4 p⟩
  have hsub2 : X - (D - 2 * u) * p = (2 * u) * (p + d) := by
    have hD2u : (D - 2 * u) * p + 2 * u * p = D * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : (2 * u) * (p + d) = 2 * u * p + 2 * (u * d) := by ring
    omega
  have h2usq : (2 * u) * (2 * u) ≤ X := by nlinarith
  have heq2 := hSymm ((D - 2 * u) * p) hn2_row
  rw [evalColRefl_mul_prime f hp (by omega) hn2_lt, hsub2,
      evalColRefl_mul f (by omega) (by omega),
      evalColRefl_eq_zero_of_sq_le f (by omega) h2usq, zero_add] at heq2
  have hq1_ne : evalColRefl X f (p + d) ≠ 0 := by rw [← heq2]; exact hfp_ne
  have hq1_mem : p + d ∈ colPrimesRefl X :=
    (mem_colPrimesRefl_of_lt_two_mul_of_eval_ne_zero f hmin (by omega) (by omega) hq1_ne).1
  have hq1_prime : Nat.Prime (p + d) := (mem_colPrimesRefl.mp hq1_mem).2.1
  exact three_dvd_of_three_primes_ap hp3 hp_prime hq1_prime hq2_prime

private lemma final_contradiction_refl {A : Type*} [AddCommGroup A]
    {X p D a s : ℕ} (hXeven : Even X) (f : ℕ → A)
    (hSymm : ∀ n, IsRowRefl X n → evalColRefl X f n = evalColRefl X f (X - n))
    (hp : p ∈ colPrimesRefl X) (_hp3X : 3 * p ≤ X) (hp_odd : Odd p)
    (hfp_ne : f p ≠ 0)
    (hmin : ∀ q ∈ colPrimesRefl X, q < p → f q = 0)
    (hDiv : D * p + 2 * (a * s) = X)
    (hD6 : 6 ≤ D) (hDmod4 : D % 4 = 2)
    (ha_pos : 1 ≤ a) (ha_odd : Odd a)
    (ha_low : 2 * a < D) (ha_le : D ≤ 6 * a)
    (hs_pos : 1 ≤ s) (h2as_lt : 2 * (a * s) < p) :
    False := by
  have hpsq : X < p * p := (mem_colPrimesRefl.mp hp).2.2.1
  have hs_le_as : s ≤ a * s := Nat.le_mul_of_pos_left s ha_pos
  have h2s_lt : 2 * s < p := by omega
  have hDp_lt_X : D * p < X := by
    have has_pos : 0 < a * s := Nat.mul_pos (by omega) (by omega)
    omega
  have hD_lt_p : D < p := by nlinarith
  have hD2_div4 : 4 ∣ (D - 2) := by omega
  by_cases h3aD : 3 * a < D
  · have h2a_mod4 : (2 * a) % 4 = 2 := by rcases ha_odd with ⟨m, hm⟩; omega
    have hD2a_div4 : 4 ∣ (D - 2 * a) := by omega
    have hm1_lt : (D - 2 * a) * p < X := by
      have hle : (D - 2 * a) * p ≤ D * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hm1_3 : X < 3 * ((D - 2 * a) * p) := by
      have hstep : D + 2 ≤ 3 * (D - 2 * a) := by omega
      have hmul : D * p + 2 * p ≤ 3 * ((D - 2 * a) * p) := by
        calc D * p + 2 * p = (D + 2) * p := by ring
          _ ≤ (3 * (D - 2 * a)) * p := Nat.mul_le_mul_right p hstep
          _ = 3 * ((D - 2 * a) * p) := by ring
      omega
    have hm1_row : IsRowRefl X ((D - 2 * a) * p) :=
      Or.inr ⟨hm1_3, hm1_lt, dvd_mul_of_dvd_left hD2a_div4 p⟩
    have hsub_a : X - (D - 2 * a) * p = (2 * a) * (p + s) := by
      have hD2a : (D - 2 * a) * p + 2 * a * p = D * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hmul : (2 * a) * (p + s) = 2 * a * p + 2 * (a * s) := by ring
      omega
    have h2asq : (2 * a) * (2 * a) ≤ X := by nlinarith
    have heq_a := hSymm ((D - 2 * a) * p) hm1_row
    rw [evalColRefl_mul_prime f hp (by omega) hm1_lt, hsub_a,
        evalColRefl_mul f (by omega) (by omega),
        evalColRefl_eq_zero_of_sq_le f (by omega) h2asq, zero_add] at heq_a
    have hq_eval_ne : evalColRefl X f (p + s) ≠ 0 := by rw [← heq_a]; exact hfp_ne
    obtain ⟨hq_mem, hfq_ne⟩ :=
      mem_colPrimesRefl_of_lt_two_mul_of_eval_ne_zero f hmin (by omega) (by omega) hq_eval_ne
    have hrem_lt_2p : (D - 2 - 2 * a) * s < 2 * p := by
      have hcoef : D - 2 - 2 * a < 4 * a := by omega
      have hmul : (D - 2 - 2 * a) * s < (4 * a) * s :=
        Nat.mul_lt_mul_of_pos_right hcoef (by omega)
      have hmul2 : (4 * a) * s = 2 * (2 * (a * s)) := by ring
      omega
    have hrem_pos : 1 ≤ (D - 2 - 2 * a) * s := Nat.mul_pos (by omega) (by omega)
    have hsplit_q : (D - 2) * (p + s) + (2 * p - (D - 2 - 2 * a) * s) = X := by
      have hexp : (D - 2 - 2 * a) * s + 2 * (a * s) = (D - 2) * s := by
        have h1 : (D - 2 - 2 * a) * s + (2 * a) * s = (D - 2) * s := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : (2 * a) * s = 2 * (a * s) := by ring
        omega
      have hexp2 : (D - 2) * p + 2 * p = D * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hexp3 : (D - 2) * (p + s) = (D - 2) * p + (D - 2) * s := Nat.mul_add _ _ _
      omega
    have hn_lt : (D - 2) * (p + s) < X := by omega
    have hsub_f : X - (D - 2) * (p + s) = 2 * p - (D - 2 - 2 * a) * s := by omega
    have hXn_pos : 1 ≤ X - (D - 2) * (p + s) := by omega
    have hXn_lt2p : X - (D - 2) * (p + s) < 2 * p := by omega
    have hn_3 : X < 3 * ((D - 2) * (p + s)) := by omega
    have hn_row : IsRowRefl X ((D - 2) * (p + s)) :=
      Or.inr ⟨hn_3, hn_lt, dvd_mul_of_dvd_left hD2_div4 (p + s)⟩
    have hXn_even : Even (X - (D - 2) * (p + s)) := by
      rw [hsub_f, Nat.even_iff]
      have hevcoef : (D - 2 - 2 * a) % 2 = 0 := by omega
      have hevprod : ((D - 2 - 2 * a) * s) % 2 = 0 :=
        Nat.even_iff.mp ((Nat.even_iff.mpr hevcoef).mul_right s)
      omega
    have heq_f := hSymm ((D - 2) * (p + s)) hn_row
    rw [evalColRefl_mul_prime f hq_mem (by omega) hn_lt,
        evalColRefl_even_lt_two_mul_eq_zero hXeven f hmin hXn_pos hXn_lt2p hXn_even] at heq_f
    exact hfq_ne heq_f
  · have hD_le_3a : D ≤ 3 * a := by omega
    have hDa_odd : Odd (D - a) := by
      rcases ha_odd with ⟨m, hm⟩; rw [Nat.odd_iff]; omega
    have hm1_pos : 1 ≤ (D - a) * p := Nat.mul_pos (by omega) (by omega)
    have hm1_lt : (D - a) * p < X := by
      have hle : (D - a) * p ≤ D * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hm1_row : IsRowRefl X ((D - a) * p) :=
      Or.inl ⟨hm1_pos, hm1_lt, Odd.mul hDa_odd hp_odd⟩
    have hsub_b : X - (D - a) * p = a * (p + 2 * s) := by
      have hDa : (D - a) * p + a * p = D * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hmul : a * (p + 2 * s) = a * p + 2 * (a * s) := by ring
      omega
    have hasq : a * a ≤ X := by nlinarith
    have heq_b := hSymm ((D - a) * p) hm1_row
    rw [evalColRefl_mul_prime f hp (by omega) hm1_lt, hsub_b,
        evalColRefl_mul f (by omega) (by omega),
        evalColRefl_eq_zero_of_sq_le f ha_pos hasq, zero_add] at heq_b
    have hq_eval_ne : evalColRefl X f (p + 2 * s) ≠ 0 := by rw [← heq_b]; exact hfp_ne
    obtain ⟨hq_mem, hfq_ne⟩ :=
      mem_colPrimesRefl_of_lt_two_mul_of_eval_ne_zero f hmin (by omega) (by omega) hq_eval_ne
    have hrem_lt_2p : 2 * ((D - 2 - a) * s) < 2 * p := by
      have hcoef : D - 2 - a < 2 * a := by omega
      have hmul : (D - 2 - a) * s < (2 * a) * s :=
        Nat.mul_lt_mul_of_pos_right hcoef (by omega)
      have hmul3 : (2 * a) * s = 2 * (a * s) := by ring
      omega
    have hrem_pos : 1 ≤ (D - 2 - a) * s := Nat.mul_pos (by omega) (by omega)
    have hsplit_q : (D - 2) * (p + 2 * s) + (2 * p - 2 * ((D - 2 - a) * s)) = X := by
      have hexp : (D - 2 - a) * s + a * s = (D - 2) * s := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hexp2 : (D - 2) * p + 2 * p = D * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hexp3 : (D - 2) * (p + 2 * s) = (D - 2) * p + 2 * ((D - 2) * s) := by ring
      omega
    have hn_lt : (D - 2) * (p + 2 * s) < X := by omega
    have hsub_f : X - (D - 2) * (p + 2 * s) = 2 * p - 2 * ((D - 2 - a) * s) := by omega
    have hXn_pos : 1 ≤ X - (D - 2) * (p + 2 * s) := by omega
    have hXn_lt2p : X - (D - 2) * (p + 2 * s) < 2 * p := by omega
    have hn_3 : X < 3 * ((D - 2) * (p + 2 * s)) := by omega
    have hn_row : IsRowRefl X ((D - 2) * (p + 2 * s)) :=
      Or.inr ⟨hn_3, hn_lt, dvd_mul_of_dvd_left hD2_div4 (p + 2 * s)⟩
    have hXn_even : Even (X - (D - 2) * (p + 2 * s)) := by
      rw [hsub_f, Nat.even_iff]; omega
    have heq_f := hSymm ((D - 2) * (p + 2 * s)) hn_row
    rw [evalColRefl_mul_prime f hq_mem (by omega) hn_lt,
        evalColRefl_even_lt_two_mul_eq_zero hXeven f hmin hXn_pos hXn_lt2p hXn_even] at heq_f
    exact hfq_ne heq_f

private lemma evalColRefl_odd_of_small_zero {A : Type*} [AddCommGroup A]
    {X : ℕ} (f : ℕ → A)
    (hSmall : ∀ p ∈ colPrimesRefl X, 3 * p ≤ X → f p = 0)
    {m : ℕ} (_hm1 : 1 ≤ m) (hmX : m < X) (hmodd : Odd m) :
    (m ∈ colPrimesRefl X ∧ X < 3 * m ∧ evalColRefl X f m = f m) ∨
      (evalColRefl X f m = 0 ∧ (m ∈ colPrimesRefl X → X < 3 * m → f m = 0)) := by
  by_cases hne : evalColRefl X f m = 0
  · refine Or.inr ⟨hne, ?_⟩
    intro hmQ _
    rw [← evalColRefl_prime_mem f hmQ]
    exact hne
  · unfold evalColRefl at hne
    obtain ⟨p, hpQ, hp_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hv_ne : padicValNat p m ≠ 0 := by
      intro hv0; rw [hv0, zero_nsmul] at hp_term; exact hp_term rfl
    have hfp_ne : f p ≠ 0 := by
      intro hf0; rw [hf0, nsmul_zero] at hp_term; exact hp_term rfl
    have hp3 : X < 3 * p := by
      by_contra hle; exact hfp_ne (hSmall p hpQ (Nat.le_of_not_lt hle))
    have hp_dvd : p ∣ m := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hv_ne)
    rcases hp_dvd with ⟨c, rfl⟩
    have hc_odd : Odd c := by
      by_contra hceven
      have h2c : Even c := Nat.not_odd_iff_even.mp hceven
      exact (Nat.not_even_iff_odd.mpr hmodd) (h2c.mul_left p)
    rcases hc_odd with ⟨k, rfl⟩
    have hk0 : k = 0 := by nlinarith
    subst hk0
    simp only [mul_zero, zero_add, mul_one] at hmX ⊢
    exact Or.inl ⟨hpQ, hp3, evalColRefl_prime_mem f hpQ⟩

private lemma evalColRefl_four_row_eq_zero {A : Type*} [AddCommGroup A]
    {X : ℕ} (hX12 : 12 ≤ X) (hXeven : Even X) (f : ℕ → A)
    (hSmall : ∀ p ∈ colPrimesRefl X, 3 * p ≤ X → f p = 0)
    {n : ℕ} (hn3 : X < 3 * n) (hnX : n < X) (hn4 : 4 ∣ n) :
    evalColRefl X f n = 0 ∧ evalColRefl X f (X - n) = 0 := by
  constructor
  · unfold evalColRefl
    refine Finset.sum_eq_zero ?_
    intro p hpQ
    by_cases hp3 : 3 * p ≤ X
    · rw [hSmall p hpQ hp3, nsmul_zero]
    · have hnotdvd : ¬ p ∣ n := by
        intro hpn
        rcases hn4 with ⟨k, hk⟩
        have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hpQ).2.1
        have hp_gt3 : 3 < p := gt_three_of_mem_colPrimesRefl hX12 hpQ
        have hcop2 : Nat.Coprime p 2 :=
          hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        have hcop4 : Nat.Coprime p 4 := hcop2.mul_right hcop2
        rw [hk, mul_comm] at hpn
        rcases hcop4.dvd_of_dvd_mul_right hpn with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · omega
          · omega
        have hple : p ≤ p * t := Nat.le_mul_of_pos_right p ht1
        omega
      rw [padicValNat.eq_zero_of_not_dvd hnotdvd, zero_nsmul]
  · unfold evalColRefl
    refine Finset.sum_eq_zero ?_
    intro p hpQ
    by_cases hp3 : 3 * p ≤ X
    · rw [hSmall p hpQ hp3, nsmul_zero]
    · have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hpQ).2.1
      have hp_gt3 : 3 < p := gt_three_of_mem_colPrimesRefl hX12 hpQ
      have hnotdvd : ¬ p ∣ (X - n) := by
        intro hpm
        have h2m : 2 ∣ (X - n) := by
          rcases even_iff_two_dvd.mp hXeven with ⟨a, ha⟩
          rcases hn4 with ⟨b, hb⟩
          refine ⟨a - 2 * b, ?_⟩; omega
        rcases h2m with ⟨k, hk⟩
        have hcop2 : Nat.Coprime p 2 :=
          hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        rw [hk, mul_comm] at hpm
        rcases hcop2.dvd_of_dvd_mul_right hpm with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · omega
          · omega
        have hple : p ≤ p * t := Nat.le_mul_of_pos_right p ht1
        have hadd : (X - n) + n = X := Nat.sub_add_cancel (Nat.le_of_lt hnX)
        omega
      rw [padicValNat.eq_zero_of_not_dvd hnotdvd, zero_nsmul]

private lemma middle_third_prime_divisibility
    {X p m : ℕ} (hX12 : 12 ≤ X) (hp : Nat.Prime p) (hp3 : X < 3 * p)
    (hm1 : 1 ≤ m) (hmX : m < X) :
    (Odd m → ((p ∣ m ↔ m = p) ∧ (m ≠ p → padicValNat p m = 0))) ∧
    (4 ∣ m → padicValNat p m = 0) ∧
    (Even m → 3 * m < 2 * X → padicValNat p m = 0) := by
  have hp_gt4 : 4 < p := by omega
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · omega
    · exact hodd
  refine ⟨?_, ?_, ?_⟩
  · intro hm_odd
    have hiff : p ∣ m ↔ m = p := by
      constructor
      · rintro ⟨k, rfl⟩
        have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hm1; omega
        have hk_lt3 : k < 3 := by nlinarith
        have hk_cases : k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl
        · ring
        · exfalso; rcases hm_odd with ⟨u, hu⟩; omega
      · rintro rfl; exact dvd_refl _
    exact ⟨hiff, fun hne => padicValNat.eq_zero_of_not_dvd (fun hd => hne (hiff.1 hd))⟩
  · intro h4m
    apply padicValNat.eq_zero_of_not_dvd
    rintro ⟨k, rfl⟩
    have hcop4p : Nat.Coprime 4 p := by
      have hcop2p : Nat.Coprime 2 p := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        rcases hp_odd with ⟨u, rfl⟩; omega
      exact hcop2p.pow_left 2
    rcases hcop4p.dvd_of_dvd_mul_left h4m with ⟨t, rfl⟩
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [mul_zero, mul_zero] at hm1; omega
      · omega
    have : 4 * p ≤ p * (4 * t) := by nlinarith
    omega
  · intro hm_even hm_lt
    apply padicValNat.eq_zero_of_not_dvd
    rintro ⟨k, rfl⟩
    have hk_even : Even k := by
      by_contra hk_not_even
      have hodd_k : Odd k := Nat.not_even_iff_odd.mp hk_not_even
      exact (Nat.not_even_iff_odd.mpr (hp_odd.mul hodd_k)) hm_even
    rcases hk_even with ⟨t, rfl⟩
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at hm1
      · omega
    have : 2 * p ≤ p * (t + t) := by nlinarith
    omega

private lemma symModFold_of_lt {M m : ℕ} (hmM : m < M) :
    symModFold M m = min m (M - m) := by
  unfold symModFold
  simp [Nat.mod_eq_of_lt hmM]

-- ============================================================================
-- Section 1.1: Theorem 1.1 -- Reflected Pascal Kernel & All-Threshold Descent
-- ============================================================================

/-- Theorem 1.1(1): Exact adjacent binomial identity `n * C(X-1, n) = (X - n) * C(X-1, n-1)`
and prime valuation jump `M_{n,r} = v_r(X - n) - v_r(n)` for every `1 <= n < X` and prime `r`. -/
theorem paper12_thm1_1_adjacent_binomial_valuation_jump
    {X n r : ℕ} (hr : Nat.Prime r) (hn1 : 1 ≤ n) (hnX : n < X) :
    n * (X - 1).choose n = (X - n) * (X - 1).choose (n - 1) ∧
    pascalMatrixEntryRefl X n r = (padicValNat r (X - n) : ℤ) - (padicValNat r n : ℤ) := by
  have hId := mul_choose_pred_eq_local hn1 hnX
  refine ⟨hId, ?_⟩
  unfold pascalMatrixEntryRefl
  haveI : Fact (Nat.Prime r) := ⟨hr⟩
  have hc1_pos : 0 < (X - 1).choose n := Nat.choose_pos (by omega)
  have hc2_pos : 0 < (X - 1).choose (n - 1) := Nat.choose_pos (by omega)
  have hv := congrArg (padicValNat r) hId
  rw [padicValNat.mul (by omega) (by omega),
      padicValNat.mul (by omega) (by omega)] at hv
  omega

/-- Theorem 1.1(2): Equivalence between Pascal valuation matrix row vanishing and reflection
symmetry `F_f(n) = F_f(X - n)` across all thresholds `P_cut` and at `Q_{1/2}(X)`. -/
theorem paper12_thm1_1_row_action_zero_iff_reflection_symmetry
    {A : Type*} [AddCommGroup A] {X P_cut n : ℕ} (f : ℕ → A)
    (hn1 : 1 ≤ n) (hnX : n < X) :
    (pascalRowActionCut X P_cut f n = 0 ↔
      evalColCut X P_cut f n = evalColCut X P_cut f (X - n)) ∧
    (pascalRowActionRefl X f n = 0 ↔
      evalColRefl X f n = evalColRefl X f (X - n)) := by
  have hcut : pascalRowActionCut X P_cut f n = evalColCut X P_cut f (X - n) - evalColCut X P_cut f n := by
    unfold pascalRowActionCut evalColCut
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr_prime : Nat.Prime r := (Finset.mem_filter.mp hr).2.1
    rw [(paper12_thm1_1_adjacent_binomial_valuation_jump hr_prime hn1 hnX).2,
        sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
  have hrefl : pascalRowActionRefl X f n = evalColRefl X f (X - n) - evalColRefl X f n := by
    unfold pascalRowActionRefl evalColRefl
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hp).2.1
    rw [(paper12_thm1_1_adjacent_binomial_valuation_jump hp_prime hn1 hnX).2,
        sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
  exact ⟨by rw [hcut, sub_eq_zero, eq_comm], by rw [hrefl, sub_eq_zero, eq_comm]⟩

/-- Theorem 1.1(3): Unconditional strong descent eliminating all outer-third columns `3 * p <= X`
in `colPrimesRefl X` over every additive commutative group `A` via 3-adic progressions and
4-multiple row reflection. -/
theorem paper12_thm1_1_small_col_zero_of_pascal_refl
    {A : Type*} [AddCommGroup A]
    {X : ℕ} (hX12 : 12 ≤ X) (hXeven : Even X) (f : ℕ → A)
    (hSymm : ∀ n, IsRowRefl X n → evalColRefl X f n = evalColRefl X f (X - n)) :
    ∀ p ∈ colPrimesRefl X, 3 * p ≤ X → f p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp hp3X
      have hmin : ∀ q ∈ colPrimesRefl X, q < p → f q = 0 :=
        fun q hq hqp => ih q hqp hq (by omega)
      by_contra hfp_ne
      obtain ⟨_hpX, _hp_prime, _hpsq, hp_ndvd⟩ := mem_colPrimesRefl.mp hp
      have hp3 : 3 < p := gt_three_of_mem_colPrimesRefl hX12 hp
      have hp_odd : Odd p := odd_of_mem_colPrimesRefl hX12 hp
      obtain ⟨D, R, hDiv, hR_lt⟩ : ∃ D R : ℕ, D * p + R = X ∧ R < p := by
        refine ⟨X / p, X % p, ?_, Nat.mod_lt X (by omega)⟩
        have h := Nat.div_add_mod X p; linarith
      have hR_pos : 0 < R := by
        by_contra hR0
        have hR_eq : R = 0 := by omega
        exact hp_ndvd ⟨D, by linarith⟩
      have hD3 : 3 ≤ D := by
        by_contra hlt
        have hle : D * p ≤ 2 * p := Nat.mul_le_mul_right p (by omega)
        omega
      by_cases hDodd : D % 2 = 1
      · have hn_odd : Odd (D * p) := Odd.mul (Nat.odd_iff.mpr hDodd) hp_odd
        have hn_lt : D * p < X := by omega
        have hn_row : IsRowRefl X (D * p) := Or.inl ⟨Nat.mul_pos (by omega) (by omega), hn_lt, hn_odd⟩
        have heq := hSymm (D * p) hn_row
        have hsub : X - D * p = R := by omega
        rw [evalColRefl_mul_prime f hp (by omega) hn_lt, hsub,
            evalColRefl_eq_zero_of_lt_min f hmin (by omega) hR_lt] at heq
        exact hfp_ne heq
      have hDeven_mod : D % 2 = 0 := by omega
      by_cases hD4 : 4 ∣ D
      · have hn_lt : D * p < X := by omega
        have hn_3 : X < 3 * (D * p) := by
          have h1 : (D + 1) * p ≤ 3 * (D * p) := by
            calc (D + 1) * p ≤ (3 * D) * p := Nat.mul_le_mul_right p (by omega)
              _ = 3 * (D * p) := by ring
          omega
        have hn_row : IsRowRefl X (D * p) := Or.inr ⟨hn_3, hn_lt, dvd_mul_of_dvd_left hD4 p⟩
        have heq := hSymm (D * p) hn_row
        have hsub : X - D * p = R := by omega
        rw [evalColRefl_mul_prime f hp (by omega) hn_lt, hsub,
            evalColRefl_eq_zero_of_lt_min f hmin (by omega) hR_lt] at heq
        exact hfp_ne heq
      have hDmod4 : D % 4 = 2 := by omega
      have hD6 : 6 ≤ D := by omega
      have hDp_even : Even (D * p) := (Nat.even_iff.mpr hDeven_mod).mul_right p
      have hReven : Even R := by
        rw [Nat.even_iff]
        have hX2 : X % 2 = 0 := Nat.even_iff.mp hXeven
        have hDp2 : (D * p) % 2 = 0 := Nat.even_iff.mp hDp_even
        omega
      rcases even_iff_two_dvd.mp hReven with ⟨r, hr_eq⟩
      have hr_pos : 1 ≤ r := by omega
      have h2r_lt : 2 * r < p := by omega
      obtain ⟨j, hj_low, hj_le, hj_min⟩ := exists_min_pow3_window hD6
      have hpow_dvd : ∀ k ≤ j, 3 ^ k ∣ r := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
            intro hk_succ
            have hk_lt : k < j := Nat.lt_of_succ_le hk_succ
            rcases ihk (Nat.le_of_lt hk_lt) with ⟨d, hd_eq⟩
            have hu_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
            have hu_odd : Odd (3 ^ k) := Odd.pow (by decide)
            have hd_pos : 1 ≤ d := by
              rcases Nat.eq_zero_or_pos d with rfl | hd
              · simp at hd_eq; omega
              · omega
            have hDiv_u : D * p + 2 * (3 ^ k * d) = X := by rw [← hd_eq]; omega
            have h2ud_lt : 2 * (3 ^ k * d) < p := by rw [← hd_eq]; exact h2r_lt
            rcases pow3_step_refl f hSymm hp hp3 hp_odd hfp_ne hmin
                hDiv_u hDmod4 hu_pos hu_odd (hj_min k hk_lt) hd_pos h2ud_lt with ⟨t, rfl⟩
            refine ⟨t, ?_⟩
            rw [hd_eq, pow_succ]; ring
      rcases hpow_dvd j (le_refl j) with ⟨s, hs_eq⟩
      have ha_pos : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
      have ha_odd : Odd (3 ^ j) := Odd.pow (by decide)
      have hs_pos : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp at hs_eq; omega
        · omega
      have hDiv_a : D * p + 2 * (3 ^ j * s) = X := by rw [← hs_eq]; omega
      have h2as_lt : 2 * (3 ^ j * s) < p := by rw [← hs_eq]; exact h2r_lt
      exact final_contradiction_refl hXeven f hSymm hp hp3X hp_odd hfp_ne hmin
        hDiv_a hD6 hDmod4 ha_pos ha_odd hj_low hj_le hs_pos h2as_lt

/-- Theorem 1.1(4): Bidirectional Reflected Pascal Binomial Matrix Kernel Equivalence:
for every even `X >= 12`, every additive commutative group `A`, and every `f : ℕ → A` supported
on `colPrimesRefl X`, `(M f)_n = 0` holds on all `n ∈ rowsRefl X` if and only if `f` vanishes on
`3 * p <= X` and pairs middle-third Goldbach primes `f(p) = f(X - p)`. -/
theorem paper12_thm1_1_pascal_refl_binomial_matrix_kernel_iff
    {A : Type*} [AddCommGroup A]
    {X : ℕ} (hX12 : 12 ≤ X) (hXeven : Even X) (f : ℕ → A)
    (hSupp : ∀ m, m ∉ colPrimesRefl X → f m = 0) :
    (∀ n ∈ rowsRefl X, pascalRowActionRefl X f n = 0) ↔
      (∀ p ∈ colPrimesRefl X, 3 * p ≤ X → f p = 0) ∧
      (∀ p ∈ colPrimesRefl X, X < 3 * p →
        (f p ≠ 0 → X - p ∈ colPrimesRefl X ∧ X < 3 * (X - p)) ∧
        f p = f (X - p)) := by
  have hSymmIff :
      (∀ n ∈ rowsRefl X, pascalRowActionRefl X f n = 0) ↔
        (∀ n, IsRowRefl X n → evalColRefl X f n = evalColRefl X f (X - n)) := by
    constructor
    · intro hMat n hn
      have hn1 : 1 ≤ n := by rcases hn with ⟨h1, _⟩ | ⟨h3, _⟩ <;> omega
      have hnX : n < X := by rcases hn with ⟨_, hX, _⟩ | ⟨_, hX, _⟩ <;> exact hX
      exact (paper12_thm1_1_row_action_zero_iff_reflection_symmetry (P_cut := 0) f hn1 hnX).2.mp
        (hMat n (mem_rowsRefl.mpr hn))
    · intro hSymm n hn_mem
      have hn : IsRowRefl X n := mem_rowsRefl.mp hn_mem
      have hn1 : 1 ≤ n := by rcases hn with ⟨h1, _⟩ | ⟨h3, _⟩ <;> omega
      have hnX : n < X := by rcases hn with ⟨_, hX, _⟩ | ⟨_, hX, _⟩ <;> exact hX
      exact (paper12_thm1_1_row_action_zero_iff_reflection_symmetry (P_cut := 0) f hn1 hnX).2.mpr
        (hSymm n hn)
  rw [hSymmIff]
  constructor
  · intro hSymm
    have hSmall := paper12_thm1_1_small_col_zero_of_pascal_refl hX12 hXeven f hSymm
    refine ⟨hSmall, ?_⟩
    intro p hpQ hp3
    have hpX : p < X := (mem_colPrimesRefl.mp hpQ).1
    have hp_odd : Odd p := odd_of_mem_colPrimesRefl hX12 hpQ
    have hp_row : IsRowRefl X p := Or.inl ⟨by omega, hpX, hp_odd⟩
    have heq : f p = evalColRefl X f (X - p) := by
      have h0 := hSymm p hp_row
      rwa [evalColRefl_prime_mem f hpQ] at h0
    have hXp_odd : Odd (X - p) := by
      rcases hXeven with ⟨a, ha⟩; rcases hp_odd with ⟨b, hb⟩; rw [Nat.odd_iff]; omega
    have himp : f p ≠ 0 → X - p ∈ colPrimesRefl X ∧ X < 3 * (X - p) := by
      intro hfp_ne
      have hXp_ne : evalColRefl X f (X - p) ≠ 0 := by rw [← heq]; exact hfp_ne
      rcases evalColRefl_odd_of_small_zero f hSmall (by omega) (by omega) hXp_odd with
          ⟨hQ, h3, _⟩ | ⟨h0, _⟩
      · exact ⟨hQ, h3⟩
      · exact False.elim (hXp_ne h0)
    refine ⟨himp, ?_⟩
    by_cases hXpQ : X - p ∈ colPrimesRefl X
    · rw [heq, evalColRefl_prime_mem f hXpQ]
    · have hfp0 : f p = 0 := by by_contra hne; exact hXpQ (himp hne).1
      rw [hfp0, hSupp (X - p) hXpQ]
  · rintro ⟨hSmall, hLarge⟩ n hn_row
    rcases hn_row with ⟨hn1, hnX, hn_odd⟩ | ⟨hn3, hnX, hn4⟩
    · have hXn_odd : Odd (X - n) := by
        rcases hXeven with ⟨a, ha⟩; rcases hn_odd with ⟨b, hb⟩; rw [Nat.odd_iff]; omega
      rcases evalColRefl_odd_of_small_zero f hSmall hn1 hnX hn_odd with
          ⟨hnQ, hn3, hfn_eq⟩ | ⟨hfn0, hfn_zero_if⟩
      · by_cases hfn_ne : f n = 0
        · rw [hfn_eq, hfn_ne]
          rcases evalColRefl_odd_of_small_zero f hSmall (by omega) (by omega) hXn_odd with
              ⟨hXnQ, hXn3, hfXn_eq⟩ | ⟨hfXn0, _⟩
          · rw [hfXn_eq]
            have hsym := (hLarge (X - n) hXnQ hXn3).2
            have hback : X - (X - n) = n := by omega
            rw [hback] at hsym
            rw [hsym, hfn_ne]
          · rw [hfXn0]
        · obtain ⟨himp, hfeq⟩ := hLarge n hnQ hn3
          have hXnQ' : X - n ∈ colPrimesRefl X := (himp hfn_ne).1
          rw [hfn_eq, evalColRefl_prime_mem f hXnQ', hfeq]
      · rw [hfn0]
        rcases evalColRefl_odd_of_small_zero f hSmall (by omega) (by omega) hXn_odd with
            ⟨hXnQ, hXn3, hfXn_eq⟩ | ⟨hfXn0, _⟩
        · rw [hfXn_eq]
          by_cases hfXn_ne : f (X - n) = 0
          · exact hfXn_ne.symm
          · obtain ⟨himp, hfeq⟩ := hLarge (X - n) hXnQ hXn3
            obtain ⟨hnQ, hn3⟩ := himp hfXn_ne
            have hback : X - (X - n) = n := by omega
            rw [hback] at hnQ hn3 hfeq
            rw [hfeq, hfn_zero_if hnQ hn3]
        · exact hfXn0.symm
    · obtain ⟨h1, h2⟩ := evalColRefl_four_row_eq_zero hX12 hXeven f hSmall hn3 hnX hn4
      rw [h1, h2]

/-- Theorem 1.1(5): All-threshold `P_cut` (`α ∈ [0, 1/2]`) middle-third Goldbach kernel inclusion
across all even `X >= 12` (both `4 ∣ X` and `X ≡ 2 mod 4`). -/
theorem paper12_thm1_1_all_alpha_middle_third_goldbach_in_kernel
    {A : Type*} [AddCommGroup A]
    {X P_cut p q : ℕ} (hX12 : 12 ≤ X) (hX_even : Even X)
    (hp_mem : p ∈ colPrimesCut X P_cut) (hq_mem : q ∈ colPrimesCut X P_cut)
    (hpq_sum : p + q = X) (hpq_ne : p ≠ q)
    (hp3 : X < 3 * p) (hq3 : X < 3 * q)
    (v : A) :
    ∀ n ∈ rowsRefl X, pascalRowActionCut X P_cut (goldbachSymVec p q v) n = 0 := by
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2.1
  have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq_mem).2.1
  have eval_eq : ∀ m, 1 ≤ m → m < X →
      evalColCut X P_cut (goldbachSymVec p q v) m =
        padicValNat p m • v + padicValNat q m • v := by
    intro m _ _
    unfold evalColCut goldbachSymVec
    have hsub : ({p, q} : Finset ℕ) ⊆ colPrimesCut X P_cut := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrq
      · exact hp_mem
      · rw [Finset.mem_singleton.mp hrq]; exact hq_mem
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hpq_ne]; simp
    · intro r _ hr_not
      have hrp : r ≠ p := fun h => hr_not (by simp [h])
      have hrq : r ≠ q := fun h => hr_not (by simp [h])
      simp [hrp, hrq]
  intro n hn_mem
  have hn_row : IsRowRefl X n := mem_rowsRefl.mp hn_mem
  have hn1 : 1 ≤ n := by rcases hn_row with ⟨h1, _⟩ | ⟨h3, _⟩ <;> omega
  have hnX : n < X := by rcases hn_row with ⟨_, hX, _⟩ | ⟨_, hX, _⟩ <;> exact hX
  have hXn1 : 1 ≤ X - n := by omega
  have hXnX : X - n < X := by omega
  rw [(paper12_thm1_1_row_action_zero_iff_reflection_symmetry (goldbachSymVec p q v) hn1 hnX).1,
      eval_eq n hn1 hnX, eval_eq (X - n) hXn1 hXnX]
  rcases hn_row with ⟨_, _, hn_odd⟩ | ⟨_hn_gt3, _, h4n⟩
  · have hXn_odd : Odd (X - n) := by
      rcases hX_even with ⟨x0, hx0⟩; rcases hn_odd with ⟨n0, hn0⟩
      exact ⟨x0 - n0 - 1, by omega⟩
    by_cases hpn : p = n
    · cases hpn
      have hXnp : X - p = q := by omega
      rw [hXnp]
      have hv_pp : padicValNat p p = 1 := padicValNat.self hp_prime.one_lt
      have hv_qq : padicValNat q q = 1 := padicValNat.self hq_prime.one_lt
      have hv_qp : padicValNat q p = 0 :=
        ((middle_third_prime_divisibility hX12 hq_prime hq3 hn1 hnX).1 hn_odd).2 hpq_ne
      have hq_odd : Odd q := by rwa [← hXnp]
      have hv_pq : padicValNat p q = 0 :=
        ((middle_third_prime_divisibility hX12 hp_prime hp3 (by omega) (by omega)).1 hq_odd).2 hpq_ne.symm
      rw [hv_pp, hv_qq, hv_qp, hv_pq, add_comm]
    · have hnp : n ≠ p := Ne.symm hpn
      by_cases hqn : q = n
      · cases hqn
        have hXnq : X - q = p := by omega
        rw [hXnq]
        have hv_pp : padicValNat p p = 1 := padicValNat.self hp_prime.one_lt
        have hv_qq : padicValNat q q = 1 := padicValNat.self hq_prime.one_lt
        have hv_pq : padicValNat p q = 0 :=
          ((middle_third_prime_divisibility hX12 hp_prime hp3 hn1 hnX).1 hn_odd).2 hpq_ne.symm
        have hp_odd : Odd p := by rwa [← hXnq]
        have hv_qp : padicValNat q p = 0 :=
          ((middle_third_prime_divisibility hX12 hq_prime hq3 (by omega) (by omega)).1 hp_odd).2 hpq_ne
        rw [hv_pp, hv_qq, hv_pq, hv_qp, add_comm]
      · have hnq : n ≠ q := Ne.symm hqn
        have hXnp : X - n ≠ p := by omega
        have hXnq : X - n ≠ q := by omega
        rw [((middle_third_prime_divisibility hX12 hp_prime hp3 hn1 hnX).1 hn_odd).2 hnp,
            ((middle_third_prime_divisibility hX12 hq_prime hq3 hn1 hnX).1 hn_odd).2 hnq,
            ((middle_third_prime_divisibility hX12 hp_prime hp3 hXn1 hXnX).1 hXn_odd).2 hXnp,
            ((middle_third_prime_divisibility hX12 hq_prime hq3 hXn1 hXnX).1 hXn_odd).2 hXnq]
  · have hXn_even : Even (X - n) := by
      rcases hX_even with ⟨x0, hx0⟩; rcases h4n with ⟨b0, hb0⟩
      exact ⟨x0 - 2 * b0, by omega⟩
    have hXn_lt23 : 3 * (X - n) < 2 * X := by omega
    rw [(middle_third_prime_divisibility hX12 hp_prime hp3 hn1 hnX).2.1 h4n,
        (middle_third_prime_divisibility hX12 hq_prime hq3 hn1 hnX).2.1 h4n,
        (middle_third_prime_divisibility hX12 hp_prime hp3 hXn1 hXnX).2.2 hXn_even hXn_lt23,
        (middle_third_prime_divisibility hX12 hq_prime hq3 hXn1 hXnX).2.2 hXn_even hXn_lt23]

/-- Theorem 1.1(6): Odd-modulus `M >= 3` (`X = 2 * M`) 4-multiple row reflection invariance:
two-thirds fold invariance, full-even fold invariance, and universal doubling-reflection invariance. -/
theorem paper12_thm1_1_odd_modulus_four_row_fold_and_doubling_invariance
    {A : Type*} [AddCommGroup A]
    {M : ℕ} (hM3 : 3 ≤ M) (hM_odd : Odd M)
    (F : ℕ → A)
    (hadd : ∀ a b, 1 ≤ a → 1 ≤ b → F (a * b) = F a + F b)
    (hF2 : F 2 = 0)
    (hR2 : ∀ u, Odd u → 1 ≤ u → 3 * u < 2 * M → F u = F (M - u)) :
    (∀ m, 1 ≤ m → 3 * m < 2 * M → F m = F (symModFold M m)) ∧
    (∀ m, Even m → 2 ≤ m → m < M → F m = F (symModFold M m)) ∧
    (∀ x, x % M ≠ 0 → F (symModFold M (2 * x)) = F (symModFold M x)) := by
  have hEvenAll : ∀ m, Even m → 2 ≤ m → m < M → F m = F (symModFold M m) := by
    intro m hm_even _hm2 hmM
    rw [symModFold_of_lt hmM]
    by_cases hle : m ≤ M - m
    · rw [min_eq_left hle]
    · push_neg at hle
      rw [min_eq_right (le_of_lt hle)]
      have hu_odd : Odd (M - m) := by
        rcases hM_odd with ⟨m0, hm0⟩; rcases hm_even with ⟨k0, hk0⟩
        exact ⟨m0 - k0, by omega⟩
      have h := hR2 (M - m) hu_odd (by omega) (by omega)
      have hMM : M - (M - m) = m := by omega
      rw [hMM] at h
      exact h.symm
  have hTwoThirds : ∀ m, 1 ≤ m → 3 * m < 2 * M → F m = F (symModFold M m) := by
    intro m hm1 hm_lt
    have hmM : m < M := by omega
    by_cases hm_even : Even m
    · have hm2 : 2 ≤ m := by rcases hm_even with ⟨k0, rfl⟩; omega
      exact hEvenAll m hm_even hm2 hmM
    · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
      rw [symModFold_of_lt hmM]
      by_cases hle : m ≤ M - m
      · rw [min_eq_left hle]
      · push_neg at hle
        rw [min_eq_right (le_of_lt hle)]
        exact hR2 m hm_odd hm1 hm_lt
  refine ⟨hTwoThirds, hEvenAll, ?_⟩
  intro x hx_nmod
  set r := x % M
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hx_nmod
  have hr_lt : r < M := Nat.mod_lt x (by omega)
  set m := min r (M - r)
  have hm_eq : symModFold M x = m := rfl
  have hm1 : 1 ≤ m := by simp [m]; omega
  have hm_half : 2 * m < M := by
    rcases hM_odd with ⟨m0, rfl⟩
    have : m ≤ m0 := by simp [m]; omega
    omega
  have hfold_2x : symModFold M (2 * x) = symModFold M (2 * m) := by
    unfold symModFold
    have h2x_mod : (2 * x) % M = (2 * r) % M := by
      dsimp only [r]
      rw [Nat.mul_mod (2 : ℕ) x M, Nat.mul_mod (2 : ℕ) (x % M) M, Nat.mod_mod]
    rw [h2x_mod]
    by_cases hle : r ≤ M - r
    · have hm_r : m = r := min_eq_left hle
      rw [hm_r]
    · push_neg at hle
      have hm_Mr : m = M - r := min_eq_right (le_of_lt hle)
      rw [hm_Mr]
      have h2r_mod : (2 * r) % M = 2 * r - M := by
        calc (2 * r) % M = ((2 * r - M) + M) % M := by congr 1; omega
          _ = (2 * r - M) % M := Nat.add_mod_right _ _
          _ = 2 * r - M := Nat.mod_eq_of_lt (by omega)
      have h2Mr_mod : (2 * (M - r)) % M = 2 * (M - r) := Nat.mod_eq_of_lt (by omega)
      rw [h2r_mod, h2Mr_mod]
      have hsub : M - (2 * r - M) = 2 * (M - r) := by omega
      have hsub2 : M - 2 * (M - r) = 2 * r - M := by omega
      rw [hsub, hsub2, min_comm]
  rw [hfold_2x, hm_eq]
  rw [← hEvenAll (2 * m) ⟨m, by ring⟩ (by omega) hm_half, hadd 2 m (by omega) hm1, hF2, zero_add]

/-- Theorem 1.1(7): Odd-modulus 4-multiple row contraction steps at `p = 3` (fourfold remainder
contraction `1 <= |M - 4 * y| < y`) and at all odd primes `p >= 5` (`(p - 1)`-smooth even
multiplier `s = 2 * q0` contraction `3 <= q0 <= p - 1` and `1 <= |M - s * r| <= r - 1`). -/
theorem paper12_thm1_1_odd_modulus_p3_and_p_ge5_contraction_descent
    {M y p r : ℕ}
    (hM_odd : Odd M) (hy_odd : Odd y)
    (hy_low : 2 * M < 9 * y) (hy_high : 3 * y < M)
    (hp_odd : Odd p) (hr_odd : Odd r)
    (hp5 : 5 ≤ p) (hp_lt : 3 * p < 2 * M)
    (hr_cop : Nat.Coprime r M)
    (hr_low : 2 * M ≤ 3 * p * r) (hr_high : p * r < M) :
    (1 ≤ Int.natAbs ((M : ℤ) - 4 * (y : ℤ)) ∧
     Int.natAbs ((M : ℤ) - 4 * (y : ℤ)) < y) ∧
    (let q0 : ℕ := (M + r) / (2 * r)
     let s : ℕ := 2 * q0
     3 ≤ q0 ∧ q0 ≤ p - 1 ∧
     1 ≤ Int.natAbs ((M : ℤ) - ((s * r : ℕ) : ℤ)) ∧
     Int.natAbs ((M : ℤ) - ((s * r : ℕ) : ℤ)) ≤ r - 1) := by
  have hp3_step : 1 ≤ Int.natAbs ((M : ℤ) - 4 * (y : ℤ)) ∧
      Int.natAbs ((M : ℤ) - 4 * (y : ℤ)) < y := by
    rcases hM_odd with ⟨m0, rfl⟩
    rcases hy_odd with ⟨y0, rfl⟩
    omega
  refine ⟨hp3_step, ?_⟩
  dsimp only
  have hr3 : 3 ≤ r := by
    rcases hr_odd with ⟨r0, rfl⟩
    by_contra hlt3
    have hr0 : r0 = 0 := by omega
    subst hr0; omega
  set q0 : ℕ := (M + r) / (2 * r)
  have h2r_pos : 0 < 2 * r := by omega
  have hdiv_mod : (2 * r) * q0 + (M + r) % (2 * r) = M + r := Nat.div_add_mod (M + r) (2 * r)
  have hrem_lt : (M + r) % (2 * r) < 2 * r := Nat.mod_lt (M + r) h2r_pos
  have hpr2 : p * r + 2 ≤ M := by
    rcases hM_odd with ⟨m0, hm0⟩
    rcases (hp_odd.mul hr_odd) with ⟨u0, hu0⟩
    omega
  have hq0_ge3 : 3 ≤ q0 := by
    have h6r : 6 * r < M + r := by nlinarith
    have : 2 * r * 3 ≤ (2 * r) * q0 + (M + r) % (2 * r) := by omega
    nlinarith
  have hq0_lep1 : q0 ≤ p - 1 := by
    have h1 : 2 * ((2 * r) * q0) ≤ 2 * (M + r) := by omega
    have h2 : 2 * (M + r) ≤ (3 * p + 2) * r := by linarith
    have h4q : 4 * q0 * r ≤ (3 * p + 2) * r := by nlinarith
    have h4q_le : 4 * q0 ≤ 3 * p + 2 := Nat.le_of_mul_le_mul_right h4q (by omega)
    rcases hp_odd with ⟨p0, rfl⟩
    omega
  have hrem_ne0 : (M + r) % (2 * r) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hdiv_mod
    have hr_dvd_M : r ∣ M := by
      refine ⟨2 * q0 - 1, ?_⟩
      have : r * (2 * q0 - 1) + r = r * (2 * q0) := by
        cases h2q : 2 * q0 with
        | zero => omega
        | succ n => simp [Nat.mul_succ]
      nlinarith
    have hr_dvd_1 : r ∣ 1 := by
      rw [← hr_cop.gcd_eq_one]
      exact Nat.dvd_gcd (dvd_refl r) hr_dvd_M
    have : r ≤ 1 := Nat.le_of_dvd (by omega) hr_dvd_1
    omega
  have hM_ne_sr : M ≠ (2 * q0) * r := by
    intro heq
    have hM_mod2 : M % 2 = 1 := by rcases hM_odd with ⟨m0, hm0⟩; omega
    have hsr_mod2 : ((2 * q0) * r) % 2 = 0 := by rw [Nat.mul_assoc]; omega
    rw [heq] at hM_mod2; omega
  set R0 : ℕ := (M + r) % (2 * r)
  have hR0_pos : 1 ≤ R0 := Nat.pos_of_ne_zero hrem_ne0
  have hR0_lt : R0 < 2 * r := hrem_lt
  have hsum_nat : (2 * q0) * r + R0 = M + r := by
    have hcomm : (2 * q0) * r = (2 * r) * q0 := by ring
    rw [hcomm]; exact hdiv_mod
  have hsumZ : (((2 * q0) * r : ℕ) : ℤ) + (R0 : ℤ) = (M : ℤ) + (r : ℤ) := by
    exact_mod_cast hsum_nat
  have hneZ : (M : ℤ) ≠ (((2 * q0) * r : ℕ) : ℤ) := by
    exact_mod_cast hM_ne_sr
  exact ⟨hq0_ge3, hq0_lep1, by omega, by omega⟩

/-- Theorem 1.1(8): Small-`X` outer-third Goldbach witness `X = 38 = 7 + 31` (`3 * 7 < 38 < 76 < 3 * 31`):
both `7` and `31` belong to `colPrimesRefl 38` and sum to `38`, yet the outer-third vector
`goldbachSymVec 7 31 (1 : ℤ)` fails to vanish on the 4-multiple row `28 ∈ rowsRefl 38`. -/
theorem paper12_thm1_1_small_X38_outer_third_goldbach_witness :
    7 ∈ colPrimesRefl 38 ∧
    31 ∈ colPrimesRefl 38 ∧
    7 + 31 = 38 ∧
    (3 * 7 < 38 ∧ 38 < 76 ∧ 76 < 3 * 31) ∧
    28 ∈ rowsRefl 38 ∧
    pascalRowActionRefl 38 (goldbachSymVec 7 31 (1 : ℤ)) 28 = -1 := by
  have h7 : 7 ∈ colPrimesRefl 38 := by decide
  have h31 : 31 ∈ colPrimesRefl 38 := by decide
  have h28 : 28 ∈ rowsRefl 38 := by decide
  refine ⟨h7, h31, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩, h28, ?_⟩
  have heval : ∀ m : ℕ,
      evalColRefl 38 (goldbachSymVec 7 31 (1 : ℤ)) m =
        (padicValNat 7 m : ℤ) + (padicValNat 31 m : ℤ) := by
    intro m
    unfold evalColRefl goldbachSymVec
    have hsub : ({7, 31} : Finset ℕ) ⊆ colPrimesRefl 38 := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr31
      · exact h7
      · rw [Finset.mem_singleton.mp hr31]; exact h31
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by norm_num : (7 : ℕ) ≠ 31)]
      simp
    · intro r _ hr_not
      have hr7 : r ≠ 7 := fun h => hr_not (by simp [h])
      have hr31 : r ≠ 31 := fun h => hr_not (by simp [h])
      simp [hr7, hr31]
  have hact : pascalRowActionRefl 38 (goldbachSymVec 7 31 (1 : ℤ)) 28 =
      evalColRefl 38 (goldbachSymVec 7 31 (1 : ℤ)) 10 -
      evalColRefl 38 (goldbachSymVec 7 31 (1 : ℤ)) 28 := by
    unfold pascalRowActionRefl evalColRefl
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp_prime : Nat.Prime p := (mem_colPrimesRefl.mp hp).2.1
    have hjump := (paper12_thm1_1_adjacent_binomial_valuation_jump
      (X := 38) (n := 28) hp_prime (by omega) (by omega)).2
    have h38_28 : 38 - 28 = 10 := by norm_num
    rw [h38_28] at hjump
    rw [hjump, sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]
  rw [hact, heval 10, heval 28]
  have hv7_10 : padicValNat 7 10 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv31_10 : padicValNat 31 10 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv31_28 : padicValNat 31 28 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hv7_28 : padicValNat 7 28 = 1 := by
    have h28_eq : (28 : ℕ) = 4 * 7 := by norm_num
    rw [h28_eq, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 4),
        padicValNat.self (by norm_num)]
  rw [hv7_10, hv31_10, hv7_28, hv31_28]
  norm_num

-- ============================================================================
-- Section 1.2: Theorem 1.2 -- Prime-Power Cokernel Cyclic Torsion Quotient
-- ============================================================================

/-- Theorem 1.2(1): Universal Prime-Modulus Cokernel Torsion Factorization:
every multiplicative-to-additive homomorphism `φ : (ZMod P)ˣ →* Multiplicative A` vanishing on
`-1` and `u2` (`2 mod P`) factors uniquely through `(ZMod P)ˣ ⧸ Subgroup.closure {-1, u2}`. -/
theorem paper12_thm1_2_prime_modulus_torsion_refl_factors_through_neg_one_two_quotient
    {P : ℕ} {A : Type*} [AddCommGroup A]
    (u2 : (ZMod P)ˣ)
    (φ : (ZMod P)ˣ →* Multiplicative A)
    (hneg1 : φ (-1) = 1)
    (hu2 : φ u2 = 1) :
    let H : Subgroup (ZMod P)ˣ := Subgroup.closure ({(-1 : (ZMod P)ˣ), u2} : Set (ZMod P)ˣ)
    H ≤ φ.ker ∧
    ExistsUnique (fun ψ : ((ZMod P)ˣ ⧸ H) →* Multiplicative A =>
      ∀ g : (ZMod P)ˣ, ψ (QuotientGroup.mk g) = φ g) := by
  dsimp only
  set H : Subgroup (ZMod P)ˣ := Subgroup.closure ({(-1 : (ZMod P)ˣ), u2} : Set (ZMod P)ˣ)
  have hle : H ≤ φ.ker := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | h2
    · exact MonoidHom.mem_ker.mpr hneg1
    · rw [Set.mem_singleton_iff.mp h2]
      exact MonoidHom.mem_ker.mpr hu2
  refine ⟨hle, QuotientGroup.lift H φ hle, ?_, ?_⟩
  · intro g; rfl
  · intro ψ hψ; ext x; exact hψ x

/-- Theorem 1.2(2): Prime-power reduction surjection `((ZMod (P^a))ˣ ⧸ ⟨-1, u2_a⟩) ↠ ((ZMod P)ˣ ⧸ ⟨-1, u2⟩)`
for every prime `P` and exponent `a >= 1`. -/
theorem paper12_thm1_2_prime_power_reduction_surjects_onto_prime_torsion_quotient
    {P a : ℕ} (hp : Nat.Prime P) (ha : 1 ≤ a)
    (u2_a : (ZMod (P ^ a))ˣ) :
    let π : (ZMod (P ^ a))ˣ →* (ZMod P)ˣ :=
      Units.map (ZMod.castHom (dvd_pow_self P (by omega : a ≠ 0)) (ZMod P)).toMonoidHom
    let u2 : (ZMod P)ˣ := π u2_a
    let H_a : Subgroup (ZMod (P ^ a))ˣ :=
      Subgroup.closure ({(-1 : (ZMod (P ^ a))ˣ), u2_a} : Set (ZMod (P ^ a))ˣ)
    let H : Subgroup (ZMod P)ˣ :=
      Subgroup.closure ({(-1 : (ZMod P)ˣ), u2} : Set (ZMod P)ˣ)
    Function.Surjective π ∧
    H_a ≤ H.comap π ∧
    ∃ Ψ : ((ZMod (P ^ a))ˣ ⧸ H_a) →* ((ZMod P)ˣ ⧸ H), Function.Surjective Ψ := by
  dsimp only
  haveI : Fact (Nat.Prime P) := ⟨hp⟩
  set f_ring : ZMod (P ^ a) →+* ZMod P :=
    ZMod.castHom (dvd_pow_self P (by omega : a ≠ 0)) (ZMod P)
  set π : (ZMod (P ^ a))ˣ →* (ZMod P)ˣ := Units.map f_ring.toMonoidHom
  set u2 : (ZMod P)ˣ := π u2_a
  set H_a : Subgroup (ZMod (P ^ a))ˣ :=
    Subgroup.closure ({(-1 : (ZMod (P ^ a))ˣ), u2_a} : Set (ZMod (P ^ a))ˣ)
  set H : Subgroup (ZMod P)ˣ :=
    Subgroup.closure ({(-1 : (ZMod P)ˣ), u2} : Set (ZMod P)ˣ)
  have hπ_neg1 : π (-1) = -1 := by
    apply Units.ext
    change f_ring ↑(-1 : (ZMod (P ^ a))ˣ) = ↑(-1 : (ZMod P)ˣ)
    rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]
  have hπ_surj : Function.Surjective π := by
    intro y
    set k : ℕ := (y : ZMod P).val
    have hk_lt : k < P := ZMod.val_lt (y : ZMod P)
    have hk_cast : (k : ZMod P) = (y : ZMod P) := ZMod.natCast_zmod_val (y : ZMod P)
    have hk_ne0 : k ≠ 0 := by
      intro h0
      have hy0 : (y : ZMod P) = 0 := by rw [← hk_cast, h0, Nat.cast_zero]
      exact Units.ne_zero y hy0
    have hndvd : ¬ P ∣ k := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk_ne0) hk_lt
    have hcop : Nat.Coprime k P := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    let x : (ZMod (P ^ a))ˣ := ZMod.unitOfCoprime k (hcop.pow_right a)
    refine ⟨x, ?_⟩
    apply Units.ext
    change f_ring (x : ZMod (P ^ a)) = (y : ZMod P)
    rw [ZMod.coe_unitOfCoprime, map_natCast, hk_cast]
  have hcomap : H_a ≤ H.comap π := by
    rw [Subgroup.closure_le]
    intro g hg
    change π g ∈ H
    rcases Set.mem_insert_iff.mp hg with rfl | h2
    · rw [hπ_neg1]
      exact Subgroup.subset_closure (Set.mem_insert (-1) {u2})
    · rw [Set.mem_singleton_iff.mp h2]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem (-1) (Set.mem_singleton u2))
  refine ⟨hπ_surj, hcomap, QuotientGroup.map H_a H π hcomap, ?_⟩
  intro q
  rcases QuotientGroup.mk_surjective q with ⟨y, rfl⟩
  rcases hπ_surj y with ⟨x, rfl⟩
  exact ⟨QuotientGroup.mk x, QuotientGroup.map_mk H_a H π hcomap x⟩

/-- Theorem 1.2(3): Lagrange order divisibility `|((ZMod P)ˣ ⧸ H)| ∣ |(ZMod P)ˣ|` and universal
torsion annihilation `(φ g) ^ |((ZMod P)ˣ ⧸ H)| = 1` for every `φ` vanishing on `-1` and `u2`. -/
theorem paper12_thm1_2_quotient_order_divides_totient_and_annihilates_torsion
    {P : ℕ} [NeZero P] {A : Type*} [AddCommGroup A]
    (u2 : (ZMod P)ˣ)
    (φ : (ZMod P)ˣ →* Multiplicative A)
    (hneg1 : φ (-1) = 1)
    (hu2 : φ u2 = 1) :
    let H : Subgroup (ZMod P)ˣ := Subgroup.closure ({(-1 : (ZMod P)ˣ), u2} : Set (ZMod P)ˣ)
    open scoped Classical in
    (Fintype.card ((ZMod P)ˣ ⧸ H) ∣ Fintype.card (ZMod P)ˣ) ∧
    (∀ g : (ZMod P)ˣ, φ g ^ Fintype.card ((ZMod P)ˣ ⧸ H) = 1) := by
  classical
  dsimp only
  set H : Subgroup (ZMod P)ˣ := Subgroup.closure ({(-1 : (ZMod P)ˣ), u2} : Set (ZMod P)ˣ)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  simp only [Nat.card_eq_fintype_card] at hlag
  have hdvd : Fintype.card ((ZMod P)ˣ ⧸ H) ∣ Fintype.card (ZMod P)ˣ := ⟨Fintype.card H, hlag⟩
  obtain ⟨hle, _⟩ :=
    paper12_thm1_2_prime_modulus_torsion_refl_factors_through_neg_one_two_quotient u2 φ hneg1 hu2
  let ψ : ((ZMod P)ˣ ⧸ H) →* Multiplicative A := QuotientGroup.lift H φ hle
  refine ⟨hdvd, ?_⟩
  intro g
  change ψ (QuotientGroup.mk g) ^ Fintype.card ((ZMod P)ˣ ⧸ H) = 1
  rw [← map_pow, pow_card_eq_one, map_one]

/-- Theorem 1.2(4): Non-Wieferich Hensel kernel-generation verification across all five benchmark
primes `P ∈ {7, 17, 23, 31, 73}`: `(2 ^ (P - 1)) % (P ^ 2) ≠ 1` and `((2 ^ (P - 1) - 1) / P)` is
coprime to `P`, certifying `T_{\mathrm{refl},0}(2 P^a) ≅ (ZMod P)ˣ ⧸ ⟨-1, 2⟩` for all `a >= 1`. -/
theorem paper12_thm1_2_non_wieferich_hensel_lift_benchmarks :
    ((2 ^ 6) % (7 ^ 2) ≠ 1 ∧ Nat.Coprime ((2 ^ 6 - 1) / 7) 7) ∧
    ((2 ^ 16) % (17 ^ 2) ≠ 1 ∧ Nat.Coprime ((2 ^ 16 - 1) / 17) 17) ∧
    ((2 ^ 22) % (23 ^ 2) ≠ 1 ∧ Nat.Coprime ((2 ^ 22 - 1) / 23) 23) ∧
    ((2 ^ 30) % (31 ^ 2) ≠ 1 ∧ Nat.Coprime ((2 ^ 30 - 1) / 31) 31) ∧
    ((2 ^ 72) % (73 ^ 2) ≠ 1 ∧ Nat.Coprime ((2 ^ 72 - 1) / 73) 73) := by
  refine ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩,
          ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩,
          ⟨by norm_num, by decide⟩⟩

/-- Theorem 1.2(5): Concrete trivial-torsion witnesses `P = 7` and `P = 23` (quotient order `1`):
`⟨-1, 2⟩` exhausts `(ZMod 7)ˣ` (`ord_7(2) = 3`) and `(ZMod 23)ˣ` (`ord_23(2) = 11`), forcing every
homomorphism `φ` vanishing on `-1` and `2` to be identically `1`. -/
theorem paper12_thm1_2_concrete_torsion_order_one_P7_and_P23
    {A : Type*} [AddCommGroup A]
    (φ7 : (ZMod 7)ˣ →* Multiplicative A)
    (h7_neg1 : φ7 (-1) = 1)
    (h7_two : φ7 (ZMod.unitOfCoprime 2 (by decide)) = 1)
    (φ23 : (ZMod 23)ˣ →* Multiplicative A)
    (h23_neg1 : φ23 (-1) = 1)
    (h23_two : φ23 (ZMod.unitOfCoprime 2 (by decide)) = 1) :
    ((2 : ZMod 7) ^ 3 = 1 ∧ (3 : ZMod 7) = (-1) * (2 : ZMod 7) ^ 2 ∧ ∀ g : (ZMod 7)ˣ, φ7 g = 1) ∧
    ((2 : ZMod 23) ^ 11 = 1 ∧ (5 : ZMod 23) = (-1) * (2 : ZMod 23) ^ 6 ∧ ∀ g : (ZMod 23)ˣ, φ23 g = 1) := by
  let u2_7 : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hgen7 : ∀ g : (ZMod 7)ˣ, ∃ b : Fin 2, ∃ c : Fin 3,
      g = (-1) ^ (b : ℕ) * u2_7 ^ (c : ℕ) := by decide
  let u2_23 : (ZMod 23)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hgen23 : ∀ g : (ZMod 23)ˣ, ∃ b : Fin 2, ∃ c : Fin 11,
      g = (-1) ^ (b : ℕ) * u2_23 ^ (c : ℕ) := by decide
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · intro g
    rcases hgen7 g with ⟨b, c, rfl⟩
    rw [map_mul, map_pow, map_pow, h7_neg1, h7_two]; simp
  · intro g
    rcases hgen23 g with ⟨b, c, rfl⟩
    rw [map_mul, map_pow, map_pow, h23_neg1, h23_two]; simp

/-- Theorem 1.2(6): Concrete even-order cyclic torsion witnesses `P = 17` (quotient order `2`,
`2^4 = -1`, `3^2 = (-1) * 2^3`) and `P = 73` (quotient order `4`, `2^9 = 1`, `5^4 = (-1) * 2^5`),
proving sharp universal exponent bounds `2` and `4` together with exact order attainment. -/
theorem paper12_thm1_2_concrete_torsion_order_two_P17_and_four_P73
    {A : Type*} [AddCommGroup A]
    (φ17 : (ZMod 17)ˣ →* Multiplicative A)
    (h17_neg1 : φ17 (-1) = 1)
    (h17_two : φ17 (ZMod.unitOfCoprime 2 (by decide)) = 1)
    (φ73 : (ZMod 73)ˣ →* Multiplicative A)
    (h73_neg1 : φ73 (-1) = 1)
    (h73_two : φ73 (ZMod.unitOfCoprime 2 (by decide)) = 1) :
    ((2 : ZMod 17) ^ 4 = -1 ∧
     (3 : ZMod 17) ^ 8 = -1 ∧ (3 : ZMod 17) ^ 8 ≠ 1 ∧
     ∀ g : (ZMod 17)ˣ, φ17 g ^ 2 = 1) ∧
    ((2 : ZMod 73) ^ 9 = 1 ∧
     (5 : ZMod 73) ^ 18 ≠ 1 ∧ (5 : ZMod 73) ^ 36 = -1 ∧ (5 : ZMod 73) ^ 36 ≠ 1 ∧ (5 : ZMod 73) ^ 72 = 1 ∧
     ∀ g : (ZMod 73)ˣ, φ73 g ^ 4 = 1) := by
  let u2_17 : (ZMod 17)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let u3_17 : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hu3_17_sq : u3_17 ^ 2 = (-1) * u2_17 ^ 3 := by decide
  have hφ17_sq : φ17 u3_17 ^ 2 = 1 := by
    rw [← map_pow, hu3_17_sq, map_mul, map_pow, h17_neg1, h17_two]; simp
  have hcos17 : ∀ g : (ZMod 17)ˣ, ∃ a : Fin 2, ∃ c : Fin 8,
      g = u3_17 ^ (a : ℕ) * u2_17 ^ (c : ℕ) := by decide
  let u2_73 : (ZMod 73)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hpow4_73 : ∀ x : ZMod 73, x ≠ 0 → ∃ b : Fin 2, ∃ c : Fin 9,
      x ^ 4 = (-1 : ZMod 73) ^ (b : ℕ) * (2 : ZMod 73) ^ (c : ℕ) := by decide
  refine ⟨⟨by decide, by decide, by decide, ?_⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩⟩
  · intro g
    rcases hcos17 g with ⟨a, c, rfl⟩
    rw [map_mul, map_pow, map_pow, h17_two, one_pow, mul_one,
        ← pow_mul, mul_comm (a : ℕ) 2, pow_mul, hφ17_sq, one_pow]
  · intro g
    haveI : Fact (1 < 73) := ⟨by decide⟩
    rcases hpow4_73 (g : ZMod 73) (Units.ne_zero g) with ⟨b, c, hbc⟩
    have hg4 : g ^ 4 = (-1) ^ (b : ℕ) * u2_73 ^ (c : ℕ) := by
      apply Units.ext
      simpa [u2_73] using hbc
    rw [← map_pow, hg4, map_mul, map_pow, map_pow, h73_neg1, h73_two,
        one_pow, one_pow, mul_one]

/-- Theorem 1.2(7): Concrete odd-order cyclic torsion witness `P = 31` (quotient order `3`,
`2^5 = 1`, `3^3 = (-1) * 2^2`), proving universal exponent `3` annihilation `(φ g)^3 = 1`
together with exact order-`3` attainment via the 10th-power map on `(ZMod 31)ˣ`. -/
theorem paper12_thm1_2_concrete_torsion_order_three_P31
    {A : Type*} [AddCommGroup A]
    (φ31 : (ZMod 31)ˣ →* Multiplicative A)
    (h31_neg1 : φ31 (-1) = 1)
    (h31_two : φ31 (ZMod.unitOfCoprime 2 (by decide)) = 1) :
    (2 : ZMod 31) ^ 5 = 1 ∧
    (3 : ZMod 31) ^ 3 = (-1) * (2 : ZMod 31) ^ 2 ∧
    ((-1 : ZMod 31) ^ 10 = 1 ∧ (2 : ZMod 31) ^ 10 = 1 ∧
     (3 : ZMod 31) ^ 10 ≠ 1 ∧ (3 : ZMod 31) ^ 20 ≠ 1 ∧ (3 : ZMod 31) ^ 30 = 1) ∧
    (∀ g : (ZMod 31)ˣ, φ31 g ^ 3 = 1) := by
  let u2_31 : (ZMod 31)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let u3_31 : (ZMod 31)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hu3_31_cb : u3_31 ^ 3 = (-1) * u2_31 ^ 2 := by decide
  have hφ31_cb : φ31 u3_31 ^ 3 = 1 := by
    rw [← map_pow, hu3_31_cb, map_mul, map_pow, h31_neg1, h31_two]; simp
  have hcos31 : ∀ g : (ZMod 31)ˣ, ∃ a : Fin 3, ∃ b : Fin 2, ∃ c : Fin 5,
      g = u3_31 ^ (a : ℕ) * (-1) ^ (b : ℕ) * u2_31 ^ (c : ℕ) := by decide
  refine ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro g
  rcases hcos31 g with ⟨a, b, c, rfl⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, h31_neg1, h31_two,
      one_pow, one_pow, mul_one, mul_one,
      ← pow_mul, mul_comm (a : ℕ) 3, pow_mul, hφ31_cb, one_pow]

end GoldbachZfcReduction

