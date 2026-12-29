import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Paper 12, Module 2 (`GoldbachZfcReduction/Paper12KummerSyzygiesAndType2EulerChains.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 pure-ZFC formalization of Theorem 1.3
(`15` verified theorems, `paper12_thm1_3_*`):
Kummer `q`-adic valuation syzygy support rigidity, symmetric Goldbach all-valuation-zero collapse,
divisor-prime unit-row ultrametric vanishing, impossibility of singleton and weight-2 antisymmetric
syzygies, weight-2 symmetric `<=>` Goldbach equivalence, weight-4 syzygy center identity, reciprocal
2-cycle `<=>` even-multiplier Euler product, Exact Common Even-Multiplier Euler Factorization
`(1 + k * p1) * (1 + k * p2) = 1 + k * X = (1 + k * q1) * (1 + k * q2)`, Bezout power-collision
exclusion, Euler 4-factor residue parametrization, infinite `q`-adic Type-II Euler syzygy chains
starting at `X = 262`, first/second `q`-adic Newton moment congruences, and concrete Type-II
`X = 262` (`1 + 2 * 262 = 525`, `262 = 29 + 233 = 73 + 189 = 5 + 257`) vs Type-I `X = 6142`
witnesses.

Contains 15 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Section 1.3: Theorem 1.3 -- Kummer Syzygies & Type-II Euler Chains
-- ============================================================================

/-- Theorem 1.3(1): Symmetric Goldbach vector `e_p + e_q` (`p + q = X`) cancels adjacent binomial
valuation jumps `(v_ℓ(X - p) - v_ℓ(p)) + (v_ℓ(X - q) - v_ℓ(q)) = 0` at every modulus `ℓ`. -/
theorem paper12_thm1_3_goldbach_symmetric_syzygy_all_valuations_zero
    {X p q : ℕ} (hpq : p + q = X) (ℓ : ℕ) :
    ((padicValNat ℓ (X - p) : ℤ) - (padicValNat ℓ p : ℤ)) +
      ((padicValNat ℓ (X - q) : ℤ) - (padicValNat ℓ q : ℤ)) = 0 := by
  have hXp : X - p = q := by omega
  have hXq : X - q = p := by omega
  rw [hXp, hXq]
  ring

/-- Theorem 1.3(2): Symmetric Goldbach multiplicative reflection product `((X - p)/p) * ((X - q)/q) = 1`
in `ℚ` whenever `p ≠ 0`, `q ≠ 0`, and `p + q = X`. -/
theorem paper12_thm1_3_goldbach_symmetric_syzygy_rat_prod_eq_one
    {X p q : ℕ} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p + q = X) :
    (((X - p : ℕ) : ℚ) / (p : ℚ)) * (((X - q : ℕ) : ℚ) / (q : ℚ)) = 1 := by
  have hXp : X - p = q := by omega
  have hXq : X - q = p := by omega
  rw [hXp, hXq]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq0
  field_simp [hpQ, hqQ]

/-- Theorem 1.3(3): Divisor-prime ultrametric carry vanishing on unit rows: for any divisor `ℓ ∣ X`
and any `n ≤ X` with `¬ (ℓ ∣ n)`, `¬ (ℓ ∣ (X - n))` and `v_ℓ(X - n) - v_ℓ(n) = 0`. -/
theorem paper12_thm1_3_divisor_prime_unit_row_valuation_vanishing
    {X n ℓ : ℕ} (hℓX : ℓ ∣ X) (hnX : n ≤ X) (hℓn : ¬ ℓ ∣ n) :
    ¬ ℓ ∣ (X - n) ∧
    (padicValNat ℓ (X - n) : ℤ) - (padicValNat ℓ n : ℤ) = 0 := by
  have hℓXn : ¬ ℓ ∣ (X - n) := by
    intro hdvd
    rcases hℓX with ⟨a, ha⟩
    rcases hdvd with ⟨b, hb⟩
    apply hℓn
    refine ⟨a - b, ?_⟩
    have hsub : ℓ * (a - b) = ℓ * a - ℓ * b := Nat.mul_sub_left_distrib ℓ a b
    omega
  refine ⟨hℓXn, ?_⟩
  rw [padicValNat.eq_zero_of_not_dvd hℓXn, padicValNat.eq_zero_of_not_dvd hℓn, sub_self]

/-- Theorem 1.3(4): Impossibility of singleton unit-prime syzygies `((X - p) / p)^c = 1` (`c ≠ 0`)
for `2 < X`, prime `p < X`, and `¬ (p ∣ X)`. -/
theorem paper12_thm1_3_no_singleton_unit_prime_syzygy
    {X p : ℕ} (_hX2 : 2 < X) (hp : Nat.Prime p) (hpX : p < X) (hp_ndvd : ¬ (p ∣ X))
    {c : ℤ} (hc : c ≠ 0)
    (hsyz : (((X - p : ℕ) : ℚ) / (p : ℚ)) ^ c = 1) :
    False := by
  set u : ℚ := ((X - p : ℕ) : ℚ) / (p : ℚ)
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hXp_pos_nat : 0 < X - p := by omega
  have hXp_pos : (0 : ℚ) < ((X - p : ℕ) : ℚ) := by exact_mod_cast hXp_pos_nat
  have hu_pos : 0 < u := div_pos hXp_pos hp_pos
  have hu_eq1 : u = 1 := by
    rcases lt_trichotomy u 1 with hlt | heq | hgt
    · exfalso
      rcases lt_trichotomy c 0 with hclt | hceq | hcgt
      · have hc_eq : c = -((-c).toNat : ℤ) := by omega
        rw [hc_eq, zpow_neg, zpow_natCast] at hsyz
        have hpow_lt : u ^ (-c).toNat < 1 := pow_lt_one₀ (le_of_lt hu_pos) hlt (by omega)
        have : u ^ (-c).toNat = 1 := inv_eq_one.mp hsyz
        linarith
      · exact hc hceq
      · have hc_eq : c = (c.toNat : ℤ) := by omega
        rw [hc_eq, zpow_natCast] at hsyz
        have hpow_lt : u ^ c.toNat < 1 := pow_lt_one₀ (le_of_lt hu_pos) hlt (by omega)
        linarith
    · exact heq
    · exfalso
      rcases lt_trichotomy c 0 with hclt | hceq | hcgt
      · have hc_eq : c = -((-c).toNat : ℤ) := by omega
        rw [hc_eq, zpow_neg, zpow_natCast] at hsyz
        have h1lt : 1 < u ^ (-c).toNat := one_lt_pow₀ hgt (by omega)
        have : u ^ (-c).toNat = 1 := inv_eq_one.mp hsyz
        linarith
      · exact hc hceq
      · have hc_eq : c = (c.toNat : ℤ) := by omega
        rw [hc_eq, zpow_natCast] at hsyz
        have h1lt : 1 < u ^ c.toNat := one_lt_pow₀ hgt (by omega)
        linarith
  have hXp_eq : ((X - p : ℕ) : ℚ) = (p : ℚ) := (div_eq_one_iff_eq (ne_of_gt hp_pos)).mp hu_eq1
  have hXp_nat : X - p = p := by exact_mod_cast hXp_eq
  exact hp_ndvd ⟨2, by omega⟩

/-- Theorem 1.3(5): Impossibility of weight-2 antisymmetric syzygies `(X - p) * q = (X - q) * p`
for distinct `p ≠ q` with `p < X` and `q < X` (`0 < X`). -/
theorem paper12_thm1_3_weight_two_antisymmetric_impossible
    {X p q : ℕ} (hX0 : 0 < X) (hpX : p < X) (hqX : q < X) (hpq_ne : p ≠ q)
    (heq : (X - p) * q = (X - q) * p) :
    False := by
  have heqZ : ((X : ℤ) - (p : ℤ)) * (q : ℤ) = ((X : ℤ) - (q : ℤ)) * (p : ℤ) := by
    have h1 : ((X - p : ℕ) : ℤ) = (X : ℤ) - (p : ℤ) := Nat.cast_sub (le_of_lt hpX)
    have h2 : ((X - q : ℕ) : ℤ) = (X : ℤ) - (q : ℤ) := Nat.cast_sub (le_of_lt hqX)
    have hz : (((X - p) * q : ℕ) : ℤ) = (((X - q) * p : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at hz
    rw [h1, h2] at hz
    exact hz
  have hdiff : (X : ℤ) * ((q : ℤ) - (p : ℤ)) = 0 := by linear_combination heqZ
  have hX_ne : (X : ℤ) ≠ 0 := by omega
  have hqp0 : (q : ℤ) - (p : ℤ) = 0 := (mul_eq_zero.mp hdiff).resolve_left hX_ne
  exact hpq_ne (by omega)

/-- Theorem 1.3(6): Exact equivalence between weight-2 symmetric syzygies `(X - p) * (X - q) = p * q`
and Goldbach partitions `p + q = X` (`0 < X`, `p < X`, `q < X`). -/
theorem paper12_thm1_3_weight_two_symmetric_iff_goldbach
    {X p q : ℕ} (hX0 : 0 < X) (hpX : p < X) (hqX : q < X) :
    (X - p) * (X - q) = p * q ↔ p + q = X := by
  constructor
  · intro heq
    have heqZ : ((X : ℤ) - (p : ℤ)) * ((X : ℤ) - (q : ℤ)) = (p : ℤ) * (q : ℤ) := by
      have h1 : ((X - p : ℕ) : ℤ) = (X : ℤ) - (p : ℤ) := Nat.cast_sub (le_of_lt hpX)
      have h2 : ((X - q : ℕ) : ℤ) = (X : ℤ) - (q : ℤ) := Nat.cast_sub (le_of_lt hqX)
      have hz : (((X - p) * (X - q) : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) := by exact_mod_cast heq
      push_cast at hz
      rw [h1, h2] at hz
      exact hz
    have hfact : (X : ℤ) * ((X : ℤ) - ((p : ℤ) + (q : ℤ))) = 0 := by linear_combination heqZ
    have hX_ne : (X : ℤ) ≠ 0 := by omega
    have hsum0 : (X : ℤ) - ((p : ℤ) + (q : ℤ)) = 0 := (mul_eq_zero.mp hfact).resolve_left hX_ne
    omega
  · intro hsum
    have hXp : X - p = q := by omega
    have hXq : X - q = p := by omega
    rw [hXp, hXq, mul_comm]

/-- Theorem 1.3(7): Exact center identity for weight-4 zero-degree syzygies:
`(X - p1) * (X - p2) * (q1 * q2) = (X - q1) * (X - q2) * (p1 * p2)` at `X ≠ 0` implies
`(q1 * q2 - p1 * p2) * X = q1 * q2 * (p1 + p2) - p1 * p2 * (q1 + q2)`. -/
theorem paper12_thm1_3_weight_four_syzygy_center_identity
    {X p1 p2 q1 q2 : ℤ} (hX : X ≠ 0)
    (hsyz : (X - p1) * (X - p2) * (q1 * q2) = (X - q1) * (X - q2) * (p1 * p2)) :
    (q1 * q2 - p1 * p2) * X = q1 * q2 * (p1 + p2) - p1 * p2 * (q1 + q2) := by
  have hfact : X * ((q1 * q2 - p1 * p2) * X - (q1 * q2 * (p1 + p2) - p1 * p2 * (q1 + q2))) = 0 := by
    linear_combination hsyz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hX)

/-- Theorem 1.3(8): Non-Goldbach reciprocal 2-cycle characterization (`p1 ∣ X - p2 ∧ p2 ∣ X - p1`):
for even `X` and coprime odd integers `p1, p2 < X` with `p1 + p2 < X`, mutual reflection divisibility
holds if and only if `∃ k, Even k ∧ 2 <= k ∧ (1 + k * p1) * (1 + k * p2) = 1 + k * X`
(with `X - p1 = p2 * (1 + k * p1)` and `X - p2 = p1 * (1 + k * p2)`). -/
theorem paper12_thm1_3_reciprocal_two_cycle_iff_even_euler_product
    {X p1 p2 : ℕ}
    (hX_even : Even X)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2)
    (_hp1X : p1 < X) (_hp2X : p2 < X)
    (hsum_lt : p1 + p2 < X)
    (hcop : Nat.Coprime p1 p2) :
    (p1 ∣ (X - p2) ∧ p2 ∣ (X - p1)) ↔
      ∃ k : ℕ, Even k ∧ 2 ≤ k ∧
        (1 + k * p1) * (1 + k * p2) = 1 + k * X ∧
        X - p1 = p2 * (1 + k * p1) ∧
        X - p2 = p1 * (1 + k * p2) := by
  constructor
  · rintro ⟨hd1, hd2⟩
    have hp1_sub : p1 ∣ (X - p1 - p2) := by
      have h1 : X - p1 - p2 = (X - p2) - p1 := by omega
      rw [h1]
      exact Nat.dvd_sub' hd1 (dvd_refl p1)
    have hp2_sub : p2 ∣ (X - p1 - p2) := by
      have h2 : X - p1 - p2 = (X - p1) - p2 := by omega
      rw [h2]
      exact Nat.dvd_sub' hd2 (dvd_refl p2)
    have hprod_dvd : p1 * p2 ∣ (X - p1 - p2) := hcop.mul_dvd_of_dvd_of_dvd hp1_sub hp2_sub
    rcases hprod_dvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hX_eq : X = p1 + p2 + k * (p1 * p2) := by
      have : X - p1 - p2 = k * (p1 * p2) := by rw [hk]; ring
      omega
    have hk_even : Even k := by
      rcases hX_even with ⟨x0, hx0⟩
      rcases hp1_odd with ⟨a0, rfl⟩
      rcases hp2_odd with ⟨b0, rfl⟩
      by_contra hnot
      rcases Nat.not_even_iff_odd.mp hnot with ⟨k0, rfl⟩
      have hmod1 : (x0 + x0) % 2 = 0 := by omega
      have hmod2 : ((2 * a0 + 1) + (2 * b0 + 1) + (2 * k0 + 1) * ((2 * a0 + 1) * (2 * b0 + 1))) % 2 = 1 := by
        have hodd : (2 * a0 + 1) + (2 * b0 + 1) + (2 * k0 + 1) * ((2 * a0 + 1) * (2 * b0 + 1)) =
          2 * (2 * a0 + 2 * b0 + 1 + 4 * k0 * a0 * b0 + 2 * k0 * a0 + 2 * k0 * b0 + k0 + 2 * a0 * b0) + 1 := by ring
        rw [hodd]; omega
      rw [← hx0, hX_eq] at hmod1
      omega
    have hk_ge2 : 2 ≤ k := by rcases hk_even with ⟨k0, rfl⟩; omega
    refine ⟨k, hk_even, hk_ge2, ?_, ?_, ?_⟩
    · rw [hX_eq]; ring
    · have : X - p1 = p2 + k * (p1 * p2) := by omega
      rw [this]; ring
    · have : X - p2 = p1 + k * (p1 * p2) := by omega
      rw [this]; ring
  · rintro ⟨k, _, _, _, hXp1, hXp2⟩
    exact ⟨⟨1 + k * p2, by rw [hXp2]⟩, ⟨1 + k * p1, by rw [hXp1]⟩⟩

/-- Theorem 1.3(9): Exact Common Even-Multiplier Euler Factorization classifying all weight-4
unit-prime syzygies: `(X - p1) * (X - p2) * (q1 * q2) = (X - q1) * (X - q2) * (p1 * p2)` holds
if and only if `∃ k >= 2` even with `(1 + k * p1) * (1 + k * p2) = 1 + k * X = (1 + k * q1) * (1 + k * q2)`. -/
theorem paper12_thm1_3_weight_four_syzygy_iff_common_even_multiplier
    {X p1 p2 q1 q2 : ℕ}
    (hX_even : Even X) (hX4 : 4 ≤ X)
    (hp1_odd : Odd p1) (_hp2_odd : Odd p2)
    (hp1X : p1 < X) (hp2X : p2 < X) (hq1X : q1 < X) (hq2X : q2 < X)
    (hsum_lt : p1 + p2 < X)
    (hcop_pq : Nat.Coprime (p1 * p2) (q1 * q2))
    (hcop_pX : Nat.Coprime (p1 * p2) X) :
    ((X - p1) * (X - p2) * (q1 * q2) = (X - q1) * (X - q2) * (p1 * p2)) ↔
      ∃ k : ℕ, Even k ∧ 2 ≤ k ∧
        (1 + k * p1) * (1 + k * p2) = 1 + k * X ∧
        (1 + k * q1) * (1 + k * q2) = 1 + k * X := by
  constructor
  · intro hsyz
    have hdvd_prod : p1 * p2 ∣ (X - p1) * (X - p2) * (q1 * q2) :=
      ⟨(X - q1) * (X - q2), by rw [hsyz]; ring⟩
    rcases hcop_pq.dvd_of_dvd_mul_right hdvd_prod with ⟨m, hm_p⟩
    have hp12_pos : 0 < p1 * p2 := by
      rcases hp1_odd with ⟨a, rfl⟩
      have hp2_pos : 0 < p2 := by
        by_contra h0
        have hp20 : p2 = 0 := by omega
        rw [hp20, mul_zero] at hcop_pX
        have : X = 1 := (Nat.coprime_zero_left X).mp hcop_pX
        omega
      exact Nat.mul_pos (by omega) hp2_pos
    have hm_q : (X - q1) * (X - q2) = m * (q1 * q2) := by
      have hcanc : (p1 * p2) * ((X - q1) * (X - q2)) = (p1 * p2) * (m * (q1 * q2)) := by
        calc (p1 * p2) * ((X - q1) * (X - q2)) = (X - q1) * (X - q2) * (p1 * p2) := by ring
          _ = (X - p1) * (X - p2) * (q1 * q2) := hsyz.symm
          _ = (p1 * p2 * m) * (q1 * q2) := by rw [hm_p]
          _ = (p1 * p2) * (m * (q1 * q2)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp12_pos hcanc
    have hm_ge2 : 2 ≤ m := by
      have hgt : p1 * p2 < (X - p1) * (X - p2) := by
        have hposZ : (0 : ℤ) < (X : ℤ) * ((X : ℤ) - (p1 : ℤ) - (p2 : ℤ)) := by
          have : (0 : ℤ) < (X : ℤ) := by omega
          have : (0 : ℤ) < (X : ℤ) - (p1 : ℤ) - (p2 : ℤ) := by omega
          positivity
        have hsub1 : ((X - p1 : ℕ) : ℤ) = (X : ℤ) - (p1 : ℤ) := Nat.cast_sub (le_of_lt hp1X)
        have hsub2 : ((X - p2 : ℕ) : ℤ) = (X : ℤ) - (p2 : ℤ) := Nat.cast_sub (le_of_lt hp2X)
        have hltZ : ((p1 * p2 : ℕ) : ℤ) < (((X - p1) * (X - p2) : ℕ) : ℤ) := by
          push_cast; rw [hsub1, hsub2]; linarith
        exact_mod_cast hltZ
      rw [hm_p] at hgt
      have hm1 : 1 < m := by nlinarith
      omega
    have heq_p : X * (X - (p1 + p2)) = (m - 1) * (p1 * p2) := by
      have hZ : (X : ℤ) * ((X : ℤ) - ((p1 : ℤ) + (p2 : ℤ))) =
          ((m : ℤ) - 1) * ((p1 : ℤ) * (p2 : ℤ)) := by
        have hsub1 : ((X - p1 : ℕ) : ℤ) = (X : ℤ) - (p1 : ℤ) := Nat.cast_sub (le_of_lt hp1X)
        have hsub2 : ((X - p2 : ℕ) : ℤ) = (X : ℤ) - (p2 : ℤ) := Nat.cast_sub (le_of_lt hp2X)
        have hmZ : (((X - p1) * (X - p2) : ℕ) : ℤ) = ((p1 * p2 * m : ℕ) : ℤ) := by
          exact_mod_cast hm_p
        push_cast at hmZ; rw [hsub1, hsub2] at hmZ; linear_combination hmZ
      have hsub_sum : ((X - (p1 + p2) : ℕ) : ℤ) = (X : ℤ) - ((p1 : ℤ) + (p2 : ℤ)) := by
        rw [Nat.cast_sub (le_of_lt hsum_lt)]; push_cast; ring
      have hsub_m : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hNatZ : ((X * (X - (p1 + p2)) : ℕ) : ℤ) = (((m - 1) * (p1 * p2) : ℕ) : ℤ) := by
        push_cast; rw [hsub_sum, hsub_m]; exact hZ
      exact_mod_cast hNatZ
    rcases hcop_pX.symm.dvd_of_dvd_mul_right ⟨X - (p1 + p2), heq_p.symm⟩ with ⟨k, hk⟩
    have hm_eq : m = 1 + k * X := by rw [mul_comm X k] at hk; omega
    have hfac_p : (1 + k * p1) * (1 + k * p2) = 1 + k * X := by
      have hcancX : X * (X - (p1 + p2)) = X * (k * (p1 * p2)) := by rw [heq_p, hk]; ring
      have hxp : X - (p1 + p2) = k * (p1 * p2) := Nat.eq_of_mul_eq_mul_left (by omega) hcancX
      have hX_sum : X = p1 + p2 + k * (p1 * p2) := by omega
      rw [hX_sum]; ring
    have hfac_q : (1 + k * q1) * (1 + k * q2) = 1 + k * X := by
      have hZ : ((1 + k * q1 : ℕ) : ℤ) * ((1 + k * q2 : ℕ) : ℤ) = ((1 + k * X : ℕ) : ℤ) := by
        have hsub1 : ((X - q1 : ℕ) : ℤ) = (X : ℤ) - (q1 : ℤ) := Nat.cast_sub (le_of_lt hq1X)
        have hsub2 : ((X - q2 : ℕ) : ℤ) = (X : ℤ) - (q2 : ℤ) := Nat.cast_sub (le_of_lt hq2X)
        have hmqZ : (((X - q1) * (X - q2) : ℕ) : ℤ) = (((1 + k * X) * (q1 * q2) : ℕ) : ℤ) := by
          rw [← hm_eq]; exact_mod_cast hm_q
        push_cast at hmqZ ⊢
        rw [hsub1, hsub2] at hmqZ
        have hmulX : (X : ℤ) * (((1 + (k : ℤ) * q1) * (1 + (k : ℤ) * q2)) - (1 + (k : ℤ) * X)) = 0 := by
          linear_combination -(k : ℤ) * hmqZ
        have hX_ne : (X : ℤ) ≠ 0 := by omega
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmulX).resolve_left hX_ne)
      have hZ' : (((1 + k * q1) * (1 + k * q2) : ℕ) : ℤ) = ((1 + k * X : ℕ) : ℤ) := by
        push_cast; exact_mod_cast hZ
      exact_mod_cast hZ'
    have hk_even : Even k := by
      rcases hX_even with ⟨x0, rfl⟩
      rcases hp1_odd with ⟨a0, rfl⟩
      by_contra hk_not_even
      rcases Nat.not_even_iff_odd.mp hk_not_even with ⟨k0, rfl⟩
      have hlhs_mod : ((1 + (2 * k0 + 1) * (2 * a0 + 1)) * (1 + (2 * k0 + 1) * p2)) % 2 = 0 := by
        have h2 : 1 + (2 * k0 + 1) * (2 * a0 + 1) = 2 * (2 * k0 * a0 + k0 + a0 + 1) := by ring
        have h2mod : (1 + (2 * k0 + 1) * (2 * a0 + 1)) % 2 = 0 := by rw [h2]; omega
        rw [Nat.mul_mod, h2mod, zero_mul, Nat.zero_mod]
      have hrhs_mod : (1 + (2 * k0 + 1) * (x0 + x0)) % 2 = 1 := by
        have hodd_rhs : 1 + (2 * k0 + 1) * (x0 + x0) = 2 * ((2 * k0 + 1) * x0) + 1 := by ring
        rw [hodd_rhs]; omega
      rw [hfac_p] at hlhs_mod
      omega
    have hk_ge2 : 2 ≤ k := by
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [mul_zero] at hk; omega
        · omega
      rcases hk_even with ⟨k0, rfl⟩; omega
    exact ⟨k, hk_even, hk_ge2, hfac_p, hfac_q⟩
  · rintro ⟨k, _, hk2, hfac_p, hfac_q⟩
    have hk_ne0 : (k : ℤ) ≠ 0 := by omega
    have hpZ : (1 + (k : ℤ) * p1) * (1 + (k : ℤ) * p2) = 1 + (k : ℤ) * X := by exact_mod_cast hfac_p
    have hqZ : (1 + (k : ℤ) * q1) * (1 + (k : ℤ) * q2) = 1 + (k : ℤ) * X := by exact_mod_cast hfac_q
    have hXp : ((X : ℤ) - p1) * ((X : ℤ) - p2) = (1 + (k : ℤ) * X) * ((p1 : ℤ) * p2) := by
      have hmul : (k : ℤ) * (((X : ℤ) - p1) * ((X : ℤ) - p2) -
          (1 + (k : ℤ) * X) * ((p1 : ℤ) * p2)) = 0 := by linear_combination -(X : ℤ) * hpZ
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk_ne0)
    have hXq : ((X : ℤ) - q1) * ((X : ℤ) - q2) = (1 + (k : ℤ) * X) * ((q1 : ℤ) * q2) := by
      have hmul : (k : ℤ) * (((X : ℤ) - q1) * ((X : ℤ) - q2) -
          (1 + (k : ℤ) * X) * ((q1 : ℤ) * q2)) = 0 := by linear_combination -(X : ℤ) * hqZ
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk_ne0)
    have hsyzZ : (((X - p1) * (X - p2) * (q1 * q2) : ℕ) : ℤ) =
        (((X - q1) * (X - q2) * (p1 * p2) : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub (le_of_lt hp1X), Nat.cast_sub (le_of_lt hp2X),
          Nat.cast_sub (le_of_lt hq1X), Nat.cast_sub (le_of_lt hq2X)]
      linear_combination ((q1 : ℤ) * q2) * hXp - ((p1 : ℤ) * p2) * hXq
    exact_mod_cast hsyzZ

private lemma pow_mod_eq_one {u X : ℕ} (hu : u % X = 1) (hX : 1 < X) :
    ∀ n : ℕ, (u ^ n) % X = 1
  | 0 => Nat.mod_eq_of_lt hX
  | n + 1 => by
      rw [pow_succ, Nat.mul_mod, pow_mod_eq_one hu hX n, hu, one_mul, Nat.mod_eq_of_lt hX]

private lemma pow_ge_sq_of_ge_two {u n : ℕ} (_hu : 1 ≤ u) (hn : 2 ≤ n) :
    u ^ 2 ≤ u ^ n :=
  Nat.pow_le_pow_right (by omega) hn

/-- Theorem 1.3(10): Bezout exclusion of unequal-multiplier higher-power collisions:
for `X >= 4`, `1 <= k1 <= X`, `1 <= k2 <= X`, and coprime positive exponents `c, d >= 1`,
if `1 + k1 * X = u ^ d` and `1 + k2 * X = u ^ c` (`u >= 2`, `u % X = 1`), then `c = 1`, `d = 1`,
and `k1 = k2` (ruling out `(1 + k_+ * X)^c = (1 + k_- * X)^d` for `(c, d) ≠ (1, 1)`). -/
theorem paper12_thm1_3_bezout_power_collision_exclusion
    {X k1 k2 u c d : ℕ}
    (hX4 : 4 ≤ X)
    (hk1 : k1 ≤ X) (hk2 : k2 ≤ X)
    (hu2 : 2 ≤ u) (hu_mod : u % X = 1)
    (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hud : 1 + k1 * X = u ^ d)
    (huc : 1 + k2 * X = u ^ c) :
    c = 1 ∧ d = 1 ∧ k1 = k2 := by
  have hu_ge : X + 1 ≤ u := by
    have hdiv := Nat.div_add_mod u X
    rw [hu_mod] at hdiv
    rcases Nat.eq_zero_or_pos (u / X) with hq0 | hq_pos
    · rw [hq0, mul_zero, zero_add] at hdiv
      linarith
    · have hmul : X * 1 ≤ X * (u / X) := Nat.mul_le_mul_left X hq_pos
      rw [mul_one] at hmul
      linarith
  have hd_eq1 : d = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    have hsq : (X + 1) ^ 2 ≤ u ^ d :=
      le_trans (Nat.pow_le_pow_left hu_ge 2) (pow_ge_sq_of_ge_two (by omega) hd2)
    have hhi : 1 + k1 * X ≤ 1 + X * X := by
      have : k1 * X ≤ X * X := Nat.mul_le_mul_right X hk1
      omega
    nlinarith
  have hc_eq1 : c = 1 := by
    by_contra hne
    have hc2 : 2 ≤ c := by omega
    have hsq : (X + 1) ^ 2 ≤ u ^ c :=
      le_trans (Nat.pow_le_pow_left hu_ge 2) (pow_ge_sq_of_ge_two (by omega) hc2)
    have hhi : 1 + k2 * X ≤ 1 + X * X := by
      have : k2 * X ≤ X * X := Nat.mul_le_mul_right X hk2
      omega
    nlinarith
  subst hd_eq1; subst hc_eq1
  simp only [pow_one] at hud huc
  have hk_eq : k1 * X = k2 * X := by omega
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_right (by omega) hk_eq⟩

/-- Theorem 1.3(11): Euler 4-factor residue parametrization identity:
whenever `k >= 1` divides `a * c - 1`, `b * d - 1`, `a * d - 1`, and `b * c - 1` (`1 <= a, b, c, d`),
setting `p1 = (a * c - 1) / k`, `p2 = (b * d - 1) / k`, `q1 = (a * d - 1) / k`, `q2 = (b * c - 1) / k`,
and `X = (a * b * c * d - 1) / k` yields `(1 + k * p1) * (1 + k * p2) = a * b * c * d = 1 + k * X`
and `(1 + k * q1) * (1 + k * q2) = a * b * c * d`. -/
theorem paper12_thm1_3_euler_four_factor_parametrization_identity
    {k a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hac : k ∣ (a * c - 1)) (hbd : k ∣ (b * d - 1))
    (had : k ∣ (a * d - 1)) (hbc : k ∣ (b * c - 1)) :
    let p1 := (a * c - 1) / k
    let p2 := (b * d - 1) / k
    let q1 := (a * d - 1) / k
    let q2 := (b * c - 1) / k
    let X := (a * b * c * d - 1) / k
    (1 + k * p1 = a * c ∧ 1 + k * p2 = b * d ∧
     1 + k * q1 = a * d ∧ 1 + k * q2 = b * c) ∧
    ((1 + k * p1) * (1 + k * p2) = a * b * c * d ∧
     (1 + k * q1) * (1 + k * q2) = a * b * c * d ∧
     1 + k * X = a * b * c * d) := by
  dsimp only
  have hac_pos : 1 ≤ a * c := Nat.mul_pos ha hc
  have hbd_pos : 1 ≤ b * d := Nat.mul_pos hb hd
  have had_pos : 1 ≤ a * d := Nat.mul_pos ha hd
  have hbc_pos : 1 ≤ b * c := Nat.mul_pos hb hc
  have habcd_pos : 1 ≤ a * b * c * d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd
  have h1 : 1 + k * ((a * c - 1) / k) = a * c := by
    rw [Nat.mul_div_cancel' hac]; omega
  have h2 : 1 + k * ((b * d - 1) / k) = b * d := by
    rw [Nat.mul_div_cancel' hbd]; omega
  have h3 : 1 + k * ((a * d - 1) / k) = a * d := by
    rw [Nat.mul_div_cancel' had]; omega
  have h4 : 1 + k * ((b * c - 1) / k) = b * c := by
    rw [Nat.mul_div_cancel' hbc]; omega
  have habcd_dvd : k ∣ (a * b * c * d - 1) := by
    rcases hac with ⟨u, hu⟩
    rcases hbd with ⟨v, hv⟩
    have hu' : a * c = k * u + 1 := by omega
    have hv' : b * d = k * v + 1 := by omega
    have hprod : a * b * c * d = (a * c) * (b * d) := by ring
    rw [hprod, hu', hv']
    refine ⟨k * u * v + u + v, ?_⟩
    have hmul : (k * u + 1) * (k * v + 1) = k * (k * u * v + u + v) + 1 := by ring
    omega
  have hX : 1 + k * ((a * b * c * d - 1) / k) = a * b * c * d := by
    rw [Nat.mul_div_cancel' habcd_dvd]; omega
  refine ⟨⟨h1, h2, h3, h4⟩, ⟨?_, ?_, hX⟩⟩
  · rw [h1, h2]; ring
  · rw [h3, h4]; ring

/-- Theorem 1.3(12): Infinite `q`-adic Type-II Euler syzygy chain anchored at `X_0 = 262`:
for every multiplier `m >= 1` with `m % 4 = 1` (in particular `m = q ^ t` for any `q % 4 = 1`
such as `q = 5`), `X_m = (525 * m - 1) / 2` is an even integer (`X_1 = 262`) satisfying exact
common `k = 2` Euler factorization `(1 + 2 * 3) * (1 + 2 * p2_m) = 1 + 2 * X_m = 525 * m =
(1 + 2 * 7) * (1 + 2 * q2_m)` and exact weight-4 multiplicative syzygy. -/
theorem paper12_thm1_3_infinite_q_adic_euler_chain_family
    (m : ℕ) (hm1 : 1 ≤ m) (hm_mod4 : m % 4 = 1) :
    let X_m := (525 * m - 1) / 2
    let p2_m := (75 * m - 1) / 2
    let q2_m := (35 * m - 1) / 2
    Even X_m ∧
    (m = 1 → X_m = 262 ∧ p2_m = 37 ∧ q2_m = 17) ∧
    (1 + 2 * 3) * (1 + 2 * p2_m) = 1 + 2 * X_m ∧
    (1 + 2 * 7) * (1 + 2 * q2_m) = 1 + 2 * X_m ∧
    1 + 2 * X_m = 525 * m ∧
    (X_m - 3) * (X_m - p2_m) * (7 * q2_m) = (X_m - 7) * (X_m - q2_m) * (3 * p2_m) := by
  dsimp only
  have hm_odd : m % 2 = 1 := by omega
  have hX_even : Even ((525 * m - 1) / 2) := by
    refine ⟨(525 * m - 1) / 4, ?_⟩
    omega
  have hbase : m = 1 →
      (525 * m - 1) / 2 = 262 ∧ (75 * m - 1) / 2 = 37 ∧ (35 * m - 1) / 2 = 17 := by
    rintro rfl; norm_num
  have h1 : 1 + 2 * ((525 * m - 1) / 2) = 525 * m := by omega
  have hp2 : 1 + 2 * ((75 * m - 1) / 2) = 75 * m := by omega
  have hq2 : 1 + 2 * ((35 * m - 1) / 2) = 35 * m := by omega
  have hfac1 : (1 + 2 * 3) * (1 + 2 * ((75 * m - 1) / 2)) = 1 + 2 * ((525 * m - 1) / 2) := by
    rw [hp2, h1]; ring
  have hfac2 : (1 + 2 * 7) * (1 + 2 * ((35 * m - 1) / 2)) = 1 + 2 * ((525 * m - 1) / 2) := by
    rw [hq2, h1]; ring
  refine ⟨hX_even, hbase, hfac1, hfac2, h1, ?_⟩
  set X_m := (525 * m - 1) / 2
  set p2_m := (75 * m - 1) / 2
  set q2_m := (35 * m - 1) / 2
  have h3_lt : 3 < X_m := by omega
  have h7_lt : 7 < X_m := by omega
  have hp2_lt : p2_m < X_m := by omega
  have hq2_lt : q2_m < X_m := by omega
  have hpZ : (1 + 2 * (3 : ℤ)) * (1 + 2 * (p2_m : ℤ)) = 1 + 2 * (X_m : ℤ) := by exact_mod_cast hfac1
  have hqZ : (1 + 2 * (7 : ℤ)) * (1 + 2 * (q2_m : ℤ)) = 1 + 2 * (X_m : ℤ) := by exact_mod_cast hfac2
  have hXp : ((X_m : ℤ) - 3) * ((X_m : ℤ) - p2_m) = (1 + 2 * (X_m : ℤ)) * (3 * (p2_m : ℤ)) := by
    have hmul : (2 : ℤ) * (((X_m : ℤ) - 3) * ((X_m : ℤ) - p2_m) -
        (1 + 2 * (X_m : ℤ)) * (3 * (p2_m : ℤ))) = 0 := by
      linear_combination -(X_m : ℤ) * hpZ
    linarith
  have hXq : ((X_m : ℤ) - 7) * ((X_m : ℤ) - q2_m) = (1 + 2 * (X_m : ℤ)) * (7 * (q2_m : ℤ)) := by
    have hmul : (2 : ℤ) * (((X_m : ℤ) - 7) * ((X_m : ℤ) - q2_m) -
        (1 + 2 * (X_m : ℤ)) * (7 * (q2_m : ℤ))) = 0 := by
      linear_combination -(X_m : ℤ) * hqZ
    linarith
  have hsyzZ : (((X_m - 3) * (X_m - p2_m) * (7 * q2_m) : ℕ) : ℤ) =
      (((X_m - 7) * (X_m - q2_m) * (3 * p2_m) : ℕ) : ℤ) := by
    push_cast
    rw [Nat.cast_sub (le_of_lt h3_lt), Nat.cast_sub (le_of_lt hp2_lt),
        Nat.cast_sub (le_of_lt h7_lt), Nat.cast_sub (le_of_lt hq2_lt)]
    linear_combination (7 * (q2_m : ℤ)) * hXp - (3 * (p2_m : ℤ)) * hXq
  exact_mod_cast hsyzZ

/-- Theorem 1.3(13): First- and second-order `q`-adic Newton logarithm tower congruences and
Euler-Carmichael `2`-adic parity bonus (`p^2 ≡ 1 mod 8`) for weight-4 zero-degree syzygies:
`X` divides the cleared first inverse-power sum `N_1`, `X^2` divides the cleared second-order
Newton combination `2 * P * N_1 + X * N_2` modulo `X^2`, and odd primes satisfy `8 ∣ (p^2 - 1)`
so balanced `(1, 1, -1, -1)` syzygies satisfy `8 ∣ (p1^2 + p2^2 - q1^2 - q2^2)`. -/
theorem paper12_thm1_3_q_adic_newton_first_and_second_moment_congruences
    {X p1 p2 q1 q2 : ℤ} (hX : X ≠ 0)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hq1_odd : Odd q1) (hq2_odd : Odd q2)
    (hsyz : (X - p1) * (X - p2) * (q1 * q2) = (X - q1) * (X - q2) * (p1 * p2)) :
    let N1 : ℤ := q1 * q2 * (p1 + p2) - p1 * p2 * (q1 + q2)
    let N2_quad : ℤ := (q1 * q2) ^ 2 * (p1 ^ 2 + p2 ^ 2) - (p1 * p2) ^ 2 * (q1 ^ 2 + q2 ^ 2)
    (X ∣ N1) ∧
    (X ^ 2 ∣ (2 * (p1 * p2 * q1 * q2) * N1 + X * N2_quad)) ∧
    (8 ∣ (p1 ^ 2 + p2 ^ 2 - q1 ^ 2 - q2 ^ 2)) := by
  dsimp only
  have hcent := paper12_thm1_3_weight_four_syzygy_center_identity hX hsyz
  have hdvd1 : X ∣ (q1 * q2 * (p1 + p2) - p1 * p2 * (q1 + q2)) :=
    ⟨q1 * q2 - p1 * p2, by linear_combination -hcent⟩
  have hdvd2 : X ^ 2 ∣
      (2 * (p1 * p2 * q1 * q2) * (q1 * q2 * (p1 + p2) - p1 * p2 * (q1 + q2)) +
       X * ((q1 * q2) ^ 2 * (p1 ^ 2 + p2 ^ 2) - (p1 * p2) ^ 2 * (q1 ^ 2 + q2 ^ 2))) := by
    refine ⟨(q1 * q2 - p1 * p2) * (q1 * q2 * (p1 + p2) + p1 * p2 * (q1 + q2)), ?_⟩
    linear_combination -(2 * (p1 * p2 * q1 * q2) + X * (q1 * q2 * (p1 + p2) + p1 * p2 * (q1 + q2))) * hcent
  have h8 : 8 ∣ (p1 ^ 2 + p2 ^ 2 - q1 ^ 2 - q2 ^ 2) := by
    rcases hp1_odd with ⟨a1, rfl⟩
    rcases hp2_odd with ⟨a2, rfl⟩
    rcases hq1_odd with ⟨b1, rfl⟩
    rcases hq2_odd with ⟨b2, rfl⟩
    have hsq_odd : ∀ t : ℤ, 8 ∣ ((2 * t + 1) ^ 2 - 1) := by
      intro t
      by_cases ht : Even t
      · rcases ht with ⟨u, rfl⟩
        exact ⟨2 * u ^ 2 + u, by ring⟩
      · rcases Int.not_even_iff_odd.mp ht with ⟨u, rfl⟩
        exact ⟨2 * u ^ 2 + 3 * u + 1, by ring⟩
    rcases hsq_odd a1 with ⟨k1, hk1⟩
    rcases hsq_odd a2 with ⟨k2, hk2⟩
    rcases hsq_odd b1 with ⟨m1, hm1⟩
    rcases hsq_odd b2 with ⟨m2, hm2⟩
    refine ⟨k1 + k2 - m1 - m2, ?_⟩
    linear_combination hk1 + hk2 - hm1 - hm2
  exact ⟨hdvd1, hdvd2, h8⟩

/-- Theorem 1.3(14): Concrete smallest Type-II Goldbach-leaking prime syzygy witness at `X = 262`:
verifies `262 = 29 + 233 = 73 + 189 = 5 + 257`, common `k = 2` Euler factorization
`(1 + 2 * 3) * (1 + 2 * 37) = 525 = 1 + 2 * 262 = (1 + 2 * 7) * (1 + 2 * 17)`, exact weight-4
syzygy `e_3 + e_37 - e_7 - e_17`, and `5`-adic Goldbach leakage cancellation `0 + 2 = 1 + 1`. -/
theorem paper12_thm1_3_witness_type2_X262_leakage_and_decompositions :
    (262 = 29 + 233 ∧ Nat.Prime 29 ∧ Nat.Prime 233) ∧
    (262 = 73 + 189 ∧ Nat.Prime 73 ∧ ¬ Nat.Prime 189) ∧
    (262 = 5 + 257 ∧ Nat.Prime 5 ∧ Nat.Prime 257) ∧
    ((1 + 2 * 3) * (1 + 2 * 37) = 525 ∧ 1 + 2 * 262 = 525 ∧ (1 + 2 * 7) * (1 + 2 * 17) = 525) ∧
    ((262 - 3) * (262 - 37) * (7 * 17) = (262 - 7) * (262 - 17) * (3 * 37)) ∧
    (padicValNat 5 (262 - 3) + padicValNat 5 (262 - 37) = 2 ∧
     padicValNat 5 (262 - 7) + padicValNat 5 (262 - 17) = 2) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv259 : padicValNat 5 259 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv225 : padicValNat 5 225 = 2 := by
    have h225 : (225 : ℕ) = 9 * (5 * 5) := by norm_num
    rw [h225, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 9),
        padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.self (by norm_num)]
  have hv255 : padicValNat 5 255 = 1 := by
    have h255 : (255 : ℕ) = 51 * 5 := by norm_num
    rw [h255, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 51),
        padicValNat.self (by norm_num)]
  have hv245 : padicValNat 5 245 = 1 := by
    have h245 : (245 : ℕ) = 49 * 5 := by norm_num
    rw [h245, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 49),
        padicValNat.self (by norm_num)]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by
            intro h189
            have h3 := h189.eq_one_or_self_of_dvd 3 (by norm_num)
            omega⟩,
          ⟨by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num⟩,
          by norm_num,
          ⟨?_, ?_⟩⟩
  · change padicValNat 5 259 + padicValNat 5 225 = 2
    rw [hv259, hv225]
  · change padicValNat 5 255 + padicValNat 5 245 = 2
    rw [hv255, hv245]

/-- Theorem 1.3(15): Concrete Type-I autonomous syzygy witness at `X = 6142 = 2 * 37 * 83`
(`e_13 + e_227 - e_3 - e_877`, `1 + 2 * 6142 = 12285`, zero Goldbach leakage since `6142 - 5`
and `6142 - 7` are composite) and non-principal `k = 4, r ≡ 3 mod 4` witness at `X = 866`. -/
theorem paper12_thm1_3_witness_type1_X6142_autonomous_and_nonprincipal_X866 :
    (6142 = 2 * 37 * 83 ∧ Nat.Prime 37 ∧ Nat.Prime 83) ∧
    ((1 + 2 * 13) * (1 + 2 * 227) = 12285 ∧
     1 + 2 * 6142 = 12285 ∧
     (1 + 2 * 3) * (1 + 2 * 877) = 12285 ∧
     (6142 - 13) * (6142 - 227) * (3 * 877) = (6142 - 3) * (6142 - 877) * (13 * 227)) ∧
    (6142 - 5 = 17 * 19 ^ 2 ∧ 6142 - 7 = 3 * 5 * 409) ∧
    ((1 + 4 * 5) * (1 + 4 * 41) = 3465 ∧
     1 + 4 * 866 = 3465 ∧
     (1 + 4 * 11) * (1 + 4 * 19) = 3465 ∧
     (866 - 5) * (866 - 41) * (11 * 19) = (866 - 11) * (866 - 19) * (5 * 41)) := by
  refine ⟨⟨by norm_num, by decide, by decide⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end GoldbachZfcReduction

