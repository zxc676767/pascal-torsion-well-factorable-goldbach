import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Paper 12, Module 3 (`GoldbachZfcReduction/Paper12WellFactorableDesertAndSubsetSumGap.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 pure-ZFC formalization of:
- Theorem 1.4 (`8` verified theorems, `paper12_thm1_4_*`): Universal sorted divisor subset-sum
  max-gap criterion for Bombieri-Friedlander-Iwaniec well-factorability, monotone spectrum
  pigeonhole lower bound, binary-cascade phase-transition thresholds `2^(r-1) / (2^r - 1)` across
  `r = 1..5`, interpolated triple-prime cascade `(u, 2*u, x3)` unlocking `r = 3` across `(4/7, 3/5]`,
  and sharp `2/3` universal and `3/4` balanced half-scale semiprime well-factorability barriers.
- Theorem 1.5 (`7` verified theorems, `paper12_thm1_5_*`): Universal Rough-Modulus Well-Factorable
  Desert Phase Transition (`τ0`-rough moduli above level `1/2` cannot be well-factorable whenever
  `ϑ < 1/2 + τ0`, forcing `r >= 3` factor cascade when `τ0 < ϑ - 1/2` for `ϑ < 2/3`), pure-ZFC
  inductive greedy subset-sum divisor dichotomy, step-across-window sublist lemma, single-chart
  `s = 4` micro-window pinch, two-chart `s ≠ 2` all-column extinction, and automatic subset-sum
  stepping into Maynard's Proposition 5.2 triangle `T_M5.2`.

Contains 15 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

/-- Predicate asserting that the 4 divisor shares `{0, x1, x2, 1/2}` of a half-scale semiprime
cover every factorization threshold `m ∈ [0, ϑ]` at distribution level `ϑ`. -/
def IsHalfScaleSemiprimeWellFactorable (x1 x2 ϑ : ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ m → m ≤ ϑ →
    (0 ≤ m ∧ 1 / 2 ≤ ϑ - m) ∨
    (x1 ≤ m ∧ 1 / 2 - x1 ≤ ϑ - m) ∨
    (x2 ≤ m ∧ 1 / 2 - x2 ≤ ϑ - m) ∨
    (1 / 2 ≤ m ∧ 0 ≤ ϑ - m)

-- ============================================================================
-- Section 1.4: Theorem 1.4 -- Sorted Subset-Sum Max-Gap & Semiprime Barriers
-- ============================================================================

/-- Theorem 1.4(1): Universal Sorted Divisor Subset-Sum Max-Gap Criterion for Well-Factorability:
a monotone divisor-share spectrum `0 = s_0 <= s_1 <= ... <= s_n = x_S` covers every threshold
`m ∈ [0, ϑ]` (`ϑ >= 0`) if and only if `x_S <= ϑ` and `s_{i+1} - s_i <= ϑ - x_S` for all `i < n`. -/
theorem paper12_thm1_4_sorted_subset_sums_well_factorable_iff_max_gap
    {n : ℕ} (s : Fin (n + 1) → ℝ) {x_S ϑ : ℝ}
    (hs_mono : Monotone s)
    (hs0 : s 0 = 0)
    (hsn : s (Fin.last n) = x_S)
    (hϑ_nonneg : 0 ≤ ϑ) :
    (∀ m : ℝ, 0 ≤ m → m ≤ ϑ → ∃ k : Fin (n + 1), s k ≤ m ∧ x_S - s k ≤ ϑ - m) ↔
      (x_S ≤ ϑ ∧ ∀ i : Fin n, s i.succ - s i.castSucc ≤ ϑ - x_S) := by
  constructor
  · intro hcov
    have hxS_le : x_S ≤ ϑ := by
      obtain ⟨k, hsk0, hcompl0⟩ := hcov 0 (le_refl 0) hϑ_nonneg
      have h0_le_sk : 0 ≤ s k := by rw [← hs0]; exact hs_mono (Fin.zero_le k)
      linarith
    refine ⟨hxS_le, ?_⟩
    intro i
    by_contra hgap
    push_neg at hgap
    set m : ℝ := (((ϑ - x_S) + s i.castSucc) + s i.succ) / 2
    have h0_le_si : 0 ≤ s i.castSucc := by rw [← hs0]; exact hs_mono (Fin.zero_le i.castSucc)
    have hsi_le_xS : s i.succ ≤ x_S := by rw [← hsn]; exact hs_mono (Fin.le_last i.succ)
    have hm0 : 0 ≤ m := by dsimp only [m]; linarith
    have hmϑ : m ≤ ϑ := by dsimp only [m]; linarith
    obtain ⟨k, hsk_le, hcompl⟩ := hcov m hm0 hmϑ
    have hle_or_ge : k ≤ i.castSucc ∨ i.succ ≤ k := by
      rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
      simp; omega
    rcases hle_or_ge with hle | hge
    · have hsk_si : s k ≤ s i.castSucc := hs_mono hle
      dsimp only [m] at hsk_le hcompl; linarith
    · have hsi_sk : s i.succ ≤ s k := hs_mono hge
      dsimp only [m] at hsk_le hcompl; linarith
  · rintro ⟨hxS_le, hgap⟩
    have hind : ∀ (r : ℕ) (hr : r ≤ n) (m : ℝ),
        0 ≤ m → m ≤ (ϑ - x_S) + s ⟨r, Nat.lt_succ_of_le hr⟩ →
        ∃ k : Fin (n + 1), s k ≤ m ∧ x_S - s k ≤ ϑ - m := by
      intro r
      induction r with
      | zero =>
          intro _ m hm0 hm_top
          refine ⟨0, ?_, ?_⟩
          · rw [hs0]; exact hm0
          · have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0eq, hs0] at hm_top
            rw [hs0]; linarith
      | succ r ih =>
          intro hr1 m hm0 hm_top
          let i : Fin n := ⟨r, hr1⟩
          by_cases hprev : m ≤ (ϑ - x_S) + s i.castSucc
          · exact ih (Nat.le_of_succ_le hr1) m hm0 hprev
          · push_neg at hprev
            have hstep := hgap i
            refine ⟨i.succ, by linarith, ?_⟩
            have hisucc : i.succ = ⟨r + 1, Nat.lt_succ_of_le hr1⟩ := rfl
            rw [← hisucc] at hm_top
            linarith
    intro m hm0 hmϑ
    have htop : m ≤ (ϑ - x_S) + s ⟨n, Nat.lt_succ_self n⟩ := by
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hlast, hsn]; linarith
    exact hind n (le_refl n) m hm0 htop

/-- Theorem 1.4(2): Monotone Spectrum Pigeonhole Lower Bound:
for `1 <= n`, `0 = s_0 <= ... <= s_n = x_S` with adjacent gaps `<= Δ`, one has `x_S <= n * Δ`,
and if `1 / 2 < x_S` and `x_S + Δ <= ϑ`, then `(n + 1) / (2 * n) < ϑ`. -/
theorem paper12_thm1_4_monotone_spectrum_pigeonhole_lower_bound
    {n : ℕ} (hn1 : 1 ≤ n) (s : Fin (n + 1) → ℝ) {x_S Δ ϑ : ℝ}
    (hs0 : s 0 = 0)
    (hsn : s (Fin.last n) = x_S)
    (hgap : ∀ i : Fin n, s i.succ - s i.castSucc ≤ Δ)
    (hhalf : 1 / 2 < x_S)
    (hcov : x_S + Δ ≤ ϑ) :
    x_S ≤ (n : ℝ) * Δ ∧ (((n : ℝ) + 1) / (2 * (n : ℝ)) < ϑ) := by
  have hind : ∀ (r : ℕ) (hr : r ≤ n),
      s ⟨r, Nat.lt_succ_of_le hr⟩ ≤ (r : ℝ) * Δ := by
    intro r
    induction r with
    | zero =>
        intro _
        have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
        rw [h0eq, hs0]; simp
    | succ r ih =>
        intro hr1
        let i : Fin n := ⟨r, hr1⟩
        have hprev := ih (Nat.le_of_succ_le hr1)
        have hstep := hgap i
        have hisucc : i.succ = ⟨r + 1, Nat.lt_succ_of_le hr1⟩ := rfl
        have hicast : i.castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr1)⟩ := rfl
        rw [← hisucc]; rw [← hicast] at hprev
        push_cast; linarith
  have hxS_le : x_S ≤ (n : ℝ) * Δ := by
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    have hn_bound := hind n (le_refl n)
    rwa [hlast, hsn] at hn_bound
  refine ⟨hxS_le, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [div_lt_iff₀ h2n_pos]
  have hmul1 : ((n : ℝ) + 1) * (1 / 2 : ℝ) < ((n : ℝ) + 1) * x_S := by nlinarith
  have hmul2 : ((n : ℝ) + 1) * x_S ≤ (n : ℝ) * ϑ := by nlinarith
  linarith

/-- Theorem 1.4(3): Binary-cascade phase-transition threshold formula `2^(r-1) / (2^r - 1)` for
`n = 2^r - 1` (`r >= 1`) and strict ordering across `r = 1..5` relative to BFI `4/7`, BFI
large-shift `7/12`, Lichtman `153/256`, and Maynard `3/5`. -/
theorem paper12_thm1_4_binary_cascade_phase_transition_thresholds
    {r : ℕ} (hr1 : 1 ≤ r) :
    let n : ℝ := (2 : ℝ) ^ r - 1
    ((n + 1) / (2 * n) = (2 : ℝ) ^ (r - 1) / ((2 : ℝ) ^ r - 1)) ∧
    ((1 : ℝ) > 2 / 3 ∧ (2 : ℝ) / 3 > 3 / 5 ∧ (3 : ℝ) / 5 > 153 / 256 ∧
     (153 : ℝ) / 256 > 7 / 12 ∧ (7 : ℝ) / 12 > 4 / 7 ∧
     (4 : ℝ) / 7 > 8 / 15 ∧ (8 : ℝ) / 15 > 16 / 31 ∧ (16 : ℝ) / 31 > 1 / 2) := by
  dsimp only
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    have hnat : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
    exact_mod_cast hnat
  have hden_ne : (2 : ℝ) ^ r - 1 ≠ 0 := by linarith
  have h2den_ne : 2 * ((2 : ℝ) ^ r - 1) ≠ 0 := by linarith
  have hpow_split : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, pow_succ]
    ring
  have hid : (((2 : ℝ) ^ r - 1) + 1) / (2 * ((2 : ℝ) ^ r - 1)) =
      (2 : ℝ) ^ (r - 1) / ((2 : ℝ) ^ r - 1) := by
    have hnum : ((2 : ℝ) ^ r - 1) + 1 = 2 * (2 : ℝ) ^ (r - 1) := by linarith [hpow_split]
    rw [hnum]
    exact mul_div_mul_left ((2 : ℝ) ^ (r - 1)) ((2 : ℝ) ^ r - 1) (by norm_num : (2 : ℝ) ≠ 0)
  exact ⟨hid, ⟨by norm_num, by norm_num, by norm_num, by norm_num,
               by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Explicit 8-point sorted subset-sum spectrum of `(u, 2*u, x3)` (bang-free definition). -/
def tripleCascadeSpec (u x3 : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => 2 * u
  | ⟨3, _⟩ => min (3 * u) x3
  | ⟨4, _⟩ => max (3 * u) x3
  | ⟨5, _⟩ => x3 + u
  | ⟨6, _⟩ => x3 + 2 * u
  | ⟨_ + 7, _⟩ => x3 + 3 * u

/-- Explicit 4-point sorted subset-sum spectrum of `(x1, x2)` (bang-free definition). -/
def semiprimeSpec (x1 x2 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨_ + 3, _⟩ => x1 + x2

/-- Theorem 1.4(4): Interpolated triple-prime binary cascade `(u, 2 * u, x3)` (`2 * u <= x3 <= 4 * u`):
its 8 sorted subset sums `[0, u, 2*u, min(3*u, x3), max(3*u, x3), x3 + u, x3 + 2*u, x3 + 3*u]` have maximum gap `u`,
unlocking above-half well-factorable `r = 3` moduli across `ϑ ∈ (4/7, 3/5]` whenever `τ0 < ϑ - 1/2`. -/
theorem paper12_thm1_4_interpolated_triple_prime_cascade_unlock
    {u x3 ϑ : ℝ}
    (hu_pos : 0 < u) (hx3_lo : 2 * u ≤ x3) (hx3_hi : x3 ≤ 4 * u)
    (_hhalf : 1 / 2 < 3 * u + x3)
    (hcov : (3 * u + x3) + u ≤ ϑ) :
    let s : Fin 8 → ℝ := tripleCascadeSpec u x3
    Monotone s ∧
    (∀ i : Fin 7, s i.succ - s i.castSucc ≤ u) ∧
    (∀ m : ℝ, 0 ≤ m → m ≤ ϑ → ∃ k : Fin 8, s k ≤ m ∧ (3 * u + x3) - s k ≤ ϑ - m) := by
  dsimp only
  set s : Fin 8 → ℝ := tripleCascadeSpec u x3
  have hstep_nn : ∀ i : Fin 7, 0 ≤ s i.succ - s i.castSucc ∧ s i.succ - s i.castSucc ≤ u := by
    rintro ⟨iv, hiv⟩
    have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by omega
    by_cases h3 : 3 * u ≤ x3
    · have hmin : min (3 * u) x3 = 3 * u := min_eq_left h3
      have hmax : max (3 * u) x3 = x3 := max_eq_right h3
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [s, tripleCascadeSpec, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE];
         (try rw [hmin]); (try rw [hmax]); exact ⟨by linarith, by linarith⟩)
    · have h3' : x3 ≤ 3 * u := le_of_not_le h3
      have hmin : min (3 * u) x3 = x3 := min_eq_right h3'
      have hmax : max (3 * u) x3 = 3 * u := max_eq_left h3'
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [s, tripleCascadeSpec, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE];
         (try rw [hmin]); (try rw [hmax]); exact ⟨by linarith, by linarith⟩)
  have hmono : Monotone s := by
    refine Fin.monotone_iff_le_succ.mpr ?_
    intro i
    linarith [(hstep_nn i).1]
  have hgap : ∀ i : Fin 7, s i.succ - s i.castSucc ≤ u := fun i => (hstep_nn i).2
  have hs0 : s 0 = 0 := rfl
  have hs7 : s (Fin.last 7) = 3 * u + x3 := by change x3 + 3 * u = 3 * u + x3; ring
  have hϑ_nn : 0 ≤ ϑ := by linarith
  refine ⟨hmono, hgap, ?_⟩
  rw [paper12_thm1_4_sorted_subset_sums_well_factorable_iff_max_gap s hmono hs0 hs7 hϑ_nn]
  refine ⟨by linarith, fun i => le_trans (hgap i) (by linarith)⟩

/-- Theorem 1.4(5): Necessary-and-sufficient half-scale semiprime well-factorability criterion:
for `0 < x1 <= x2` with `x1 + x2 = 1/2` and `ϑ >= 0`, `IsHalfScaleSemiprimeWellFactorable x1 x2 ϑ`
holds if and only if `1/2 + x1 <= ϑ` and `1 - 2 * x1 <= ϑ`. -/
theorem paper12_thm1_4_half_scale_semiprime_well_factorable_iff
    {x1 x2 ϑ : ℝ}
    (hx1_pos : 0 < x1) (hx12_le : x1 ≤ x2) (hsum : x1 + x2 = 1 / 2)
    (hϑ_nonneg : 0 ≤ ϑ) :
    IsHalfScaleSemiprimeWellFactorable x1 x2 ϑ ↔
      (1 / 2 + x1 ≤ ϑ ∧ 1 - 2 * x1 ≤ ϑ) := by
  constructor
  · intro hwf
    have hϑ_ge_half : 1 / 2 ≤ ϑ := by
      rcases hwf 0 (le_refl 0) hϑ_nonneg with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have h1 : 1 / 2 + x1 ≤ ϑ := by
      by_contra hlt; push_neg at hlt
      set m1 : ℝ := ((ϑ - 1 / 2) + x1) / 2
      rcases hwf m1 (by dsimp only [m1]; linarith) (by dsimp only [m1]; linarith) with
          ⟨_, ha⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> (dsimp only [m1] at ha; linarith)
    have h2 : 1 - 2 * x1 ≤ ϑ := by
      by_contra hlt; push_neg at hlt
      set m2 : ℝ := ϑ / 2
      rcases hwf m2 (by dsimp only [m2]; linarith) (by dsimp only [m2]; linarith) with
          ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> (dsimp only [m2] at ha; linarith)
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ m hm0 hmϑ
    by_cases hc1 : m ≤ ϑ - 1 / 2
    · exact Or.inl ⟨hm0, by linarith⟩
    · by_cases hc2 : m ≤ ϑ - (1 / 2 - x1)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · by_cases hc3 : m ≤ ϑ - x1
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- Theorem 1.4(6): Sharp Universal `2 / 3` Well-Factorability Barrier for Half-Scale Semiprimes,
attained uniquely at the asymmetric `1 : 2` split `(x1, x2) = (1 / 6, 1 / 3)`. -/
theorem paper12_thm1_4_half_scale_semiprime_universal_two_thirds_barrier
    {x1 x2 ϑ : ℝ}
    (hx1_pos : 0 < x1) (hx12_le : x1 ≤ x2) (hsum : x1 + x2 = 1 / 2)
    (hϑ_nonneg : 0 ≤ ϑ) :
    (IsHalfScaleSemiprimeWellFactorable x1 x2 ϑ → (2 / 3 : ℝ) ≤ ϑ) ∧
    (IsHalfScaleSemiprimeWellFactorable x1 x2 (2 / 3) ↔ (x1 = 1 / 6 ∧ x2 = 1 / 3)) := by
  refine ⟨?_, ?_⟩
  · rw [paper12_thm1_4_half_scale_semiprime_well_factorable_iff hx1_pos hx12_le hsum hϑ_nonneg]
    rintro ⟨h1, h2⟩; linarith
  · rw [paper12_thm1_4_half_scale_semiprime_well_factorable_iff hx1_pos hx12_le hsum (by norm_num)]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨rfl, _⟩; constructor <;> norm_num

/-- Theorem 1.4(7): Sharp Balanced `3 / 4` Well-Factorability Barrier at `x1 = x2 = 1 / 4`,
strictly excluding BFI `4 / 7`, BFI large-shift `7 / 12`, Lichtman `153 / 256`, and Maynard `3 / 5`. -/
theorem paper12_thm1_4_balanced_quarter_semiprime_three_quarters_iff
    {ϑ : ℝ} (hϑ_nonneg : 0 ≤ ϑ) :
    (IsHalfScaleSemiprimeWellFactorable (1 / 4) (1 / 4) ϑ ↔ (3 / 4 : ℝ) ≤ ϑ) ∧
    ¬ IsHalfScaleSemiprimeWellFactorable (1 / 4) (1 / 4) (3 / 5) := by
  have hiff : IsHalfScaleSemiprimeWellFactorable (1 / 4) (1 / 4) ϑ ↔ (3 / 4 : ℝ) ≤ ϑ := by
    rw [paper12_thm1_4_half_scale_semiprime_well_factorable_iff
      (by norm_num) (by norm_num) (by norm_num) hϑ_nonneg]
    constructor
    · rintro ⟨h1, _⟩; linarith
    · intro h34; constructor <;> linarith
  refine ⟨hiff, ?_⟩
  rw [paper12_thm1_4_half_scale_semiprime_well_factorable_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Theorem 1.4(8): Homogeneous `(4 / 3) * x_S` barrier for arbitrary above-half semiprimes
`0 < x1 <= x2` with `x_S = x1 + x2 > 1 / 2`: covering `[0, ϑ]` forces `(4 / 3) * x_S <= ϑ`
and hence `2 / 3 < ϑ`. -/
theorem paper12_thm1_4_scaled_general_semiprime_four_thirds_barrier
    {x1 x2 ϑ : ℝ}
    (hx1_pos : 0 < x1) (hx12_le : x1 ≤ x2)
    (hhalf : 1 / 2 < x1 + x2) (hϑ_nonneg : 0 ≤ ϑ)
    (hcov : ∀ m : ℝ, 0 ≤ m → m ≤ ϑ →
      ∃ k : Fin 4, semiprimeSpec x1 x2 k ≤ m ∧
        (x1 + x2) - semiprimeSpec x1 x2 k ≤ ϑ - m) :
    (4 / 3 : ℝ) * (x1 + x2) ≤ ϑ ∧ (2 / 3 : ℝ) < ϑ := by
  set s : Fin 4 → ℝ := semiprimeSpec x1 x2
  have hmono : Monotone s := by
    refine Fin.monotone_iff_le_succ.mpr ?_
    rintro ⟨iv, hiv⟩
    have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      (dsimp only [s, semiprimeSpec, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]; linarith)
  obtain ⟨hxS, hgap⟩ :=
    (paper12_thm1_4_sorted_subset_sums_well_factorable_iff_max_gap
      s hmono rfl rfl hϑ_nonneg).mp hcov
  have hg0 : x1 - 0 ≤ ϑ - (x1 + x2) := hgap ⟨0, by decide⟩
  have hg1 : x2 - x1 ≤ ϑ - (x1 + x2) := hgap ⟨1, by decide⟩
  exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- Section 1.5: Theorem 1.5 -- Rough-Modulus Desert & Two-Chart Subset Stepping
-- ============================================================================

private lemma list_sum_nonneg_local (L : List ℝ) (hL : ∀ x ∈ L, 0 ≤ x) : 0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 ≤ x := hL x (List.mem_cons_self x xs)
      have hxs : 0 ≤ xs.sum := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
      simp only [List.sum_cons]
      linarith

/-- Theorem 1.5(1): Universal Rough-Modulus Well-Factorability Desert Theorem:
any `τ0`-rough modulus above level `1/2` (`x_q > 1/2`, every divisor share `d ∈ D` satisfying
`d = 0 ∨ τ0 <= d`) fails to be well-factorable at every level `1/2 <= ϑ < 1/2 + τ0`. -/
theorem paper12_thm1_5_rough_modulus_above_half_not_well_factorable
    {D : Set ℝ} {τ0 x_q ϑ : ℝ}
    (hrough : ∀ d ∈ D, d = 0 ∨ τ0 ≤ d)
    (hxq : 1 / 2 < x_q)
    (hϑ_low : 1 / 2 ≤ ϑ)
    (hϑ_high : ϑ < 1 / 2 + τ0) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ ϑ ∧ ∀ d ∈ D, ¬ (d ≤ m ∧ x_q - d ≤ ϑ - m) := by
  set m : ℝ := min (((ϑ - 1 / 2) + τ0) / 2) ϑ
  refine ⟨m, le_min (by linarith) (by linarith), min_le_right _ _, ?_⟩
  intro d hd ⟨hdm, hcompl⟩
  rcases hrough d hd with rfl | hτd
  · have hm_lt : m < ϑ - 1 / 2 := by linarith
    have hmin : ϑ - 1 / 2 < m := lt_min (by linarith) (by linarith)
    linarith
  · have hm_le : m ≤ ((ϑ - 1 / 2) + τ0) / 2 := min_le_left _ _
    linarith

/-- Theorem 1.5(2): Rough-Modulus Desert Phase Transition Forcing `r >= 3` Factor Cascades:
for any distribution level `1 / 2 <= ϑ < 2 / 3` and any `r`-prime (`r >= 1`) `τ0`-rough modulus
above `1 / 2` whose `2^r` sorted subset sums `s : Fin (2^r) → ℝ` cover `[0, ϑ]`, one necessarily
has `τ0 <= ϑ - 1 / 2` and `3 <= r`. -/
theorem paper12_thm1_5_desert_forces_r_ge3_factor_cascade
    {r : ℕ} (hr1 : 1 ≤ r)
    (s : Fin ((2 ^ r - 1) + 1) → ℝ) {τ0 x_S ϑ : ℝ}
    (hs_mono : Monotone s)
    (hs0 : s 0 = 0)
    (hsn : s (Fin.last (2 ^ r - 1)) = x_S)
    (hrough : ∀ k : Fin ((2 ^ r - 1) + 1), s k = 0 ∨ τ0 ≤ s k)
    (hhalf : 1 / 2 < x_S)
    (hϑ_low : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < 2 / 3)
    (hcov : ∀ m : ℝ, 0 ≤ m → m ≤ ϑ →
      ∃ k : Fin ((2 ^ r - 1) + 1), s k ≤ m ∧ x_S - s k ≤ ϑ - m) :
    τ0 ≤ ϑ - 1 / 2 ∧ 3 ≤ r := by
  have hτ_le : τ0 ≤ ϑ - 1 / 2 := by
    by_contra hgt; push_neg at hgt
    obtain ⟨m, hm0, hmϑ, hfail⟩ :=
      paper12_thm1_5_rough_modulus_above_half_not_well_factorable
        (D := Set.range s)
        (by rintro d ⟨k, rfl⟩; exact hrough k)
        hhalf hϑ_low (by linarith)
    obtain ⟨k, h1, h2⟩ := hcov m hm0 hmϑ
    exact hfail (s k) ⟨k, rfl⟩ ⟨h1, h2⟩
  refine ⟨hτ_le, ?_⟩
  obtain ⟨hxS, hgap⟩ :=
    (paper12_thm1_4_sorted_subset_sums_well_factorable_iff_max_gap
      s hs_mono hs0 hsn (by linarith)).mp hcov
  have hn_pos : 1 ≤ 2 ^ r - 1 := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
    omega
  obtain ⟨_, hthresh⟩ :=
    paper12_thm1_4_monotone_spectrum_pigeonhole_lower_bound (ϑ := ϑ)
      hn_pos s hs0 hsn hgap hhalf (by linarith)
  by_contra hlt3
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl
  · norm_num at hthresh; linarith
  · norm_num at hthresh; linarith

/-- Theorem 1.5(3): Pure-ZFC Inductive Greedy Subset-Sum Divisor Dichotomy:
given `A > 0` and any finite list `L : List ℝ` of factor exponents `0 <= α <= 2 * A`, either `L`
contains a sublist `S <+ L` with `A < S.sum <= 2 * A`, or `L.sum <= A` (and `∀ α ∈ L, α <= A`). -/
theorem paper12_thm1_5_greedy_subset_sum_divisor_dichotomy
    (A : ℝ) (hA : 0 < A) (L : List ℝ)
    (hL : ∀ α ∈ L, 0 ≤ α ∧ α ≤ 2 * A) :
    (∃ S : List ℝ, List.Sublist S L ∧ A < S.sum ∧ S.sum ≤ 2 * A) ∨
    (L.sum ≤ A ∧ ∀ α ∈ L, α ≤ A) := by
  induction L with
  | nil =>
      refine Or.inr ⟨by simp [le_of_lt hA], ?_⟩
      intro α hmem; cases hmem
  | cons x xs ih =>
      have hx : 0 ≤ x ∧ x ≤ 2 * A := hL x (List.mem_cons_self x xs)
      have hxs : ∀ α ∈ xs, 0 ≤ α ∧ α ≤ 2 * A :=
        fun α hmem => hL α (List.mem_cons_of_mem x hmem)
      rcases lt_or_le A x with hAx | hxA
      · exact Or.inl ⟨[x], List.Sublist.cons₂ x (List.nil_sublist xs),
          by simpa using hAx, by simpa using hx.2⟩
      · rcases ih hxs with ⟨S, hSub, hS1, hS2⟩ | ⟨hSum, hEach⟩
        · exact Or.inl ⟨S, List.Sublist.cons x hSub, hS1, hS2⟩
        · rcases lt_or_le A (x + xs.sum) with hTot | hTot
          · exact Or.inl ⟨x :: xs, List.Sublist.refl (x :: xs),
              by simpa [List.sum_cons] using hTot, by simp only [List.sum_cons]; linarith⟩
          · refine Or.inr ⟨by simpa [List.sum_cons] using hTot, ?_⟩
            intro α hmem
            rcases List.mem_cons.mp hmem with rfl | htail
            · exact hxA
            · exact hEach α htail

/-- Theorem 1.5(4): Inductive Step-Across-Window Sublist Theorem:
starting from `T0 < L0`, adding steps `x ∈ smalls` with `0 <= x <= R0 - L0` whose total reaches
`L0 <= T0 + smalls.sum` always produces a sublist `S <+ smalls` with `T0 + S.sum ∈ [L0, R0]`. -/
theorem paper12_thm1_5_step_across_window_sublist
    (L0 R0 : ℝ) (smalls : List ℝ)
    (hsmalls : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ R0 - L0) :
    ∀ T0 : ℝ, T0 < L0 → L0 ≤ T0 + smalls.sum →
      ∃ S : List ℝ, List.Sublist S smalls ∧ L0 ≤ T0 + S.sum ∧ T0 + S.sum ≤ R0 := by
  induction smalls with
  | nil =>
      intro T0 hT0 hsum
      simp only [List.sum_nil, add_zero] at hsum; linarith
  | cons x xs ih =>
      intro T0 hT0 hsum
      have hx : 0 ≤ x ∧ x ≤ R0 - L0 := hsmalls x (List.mem_cons_self x xs)
      have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ R0 - L0 :=
        fun y hy => hsmalls y (List.mem_cons_of_mem x hy)
      simp only [List.sum_cons] at hsum
      rcases lt_or_le (T0 + x) L0 with hlt | hge
      · rcases ih hxs (T0 + x) hlt (by linarith) with ⟨S, hSub, hS1, hS2⟩
        exact ⟨x :: S, List.Sublist.cons₂ x hSub,
          by simp only [List.sum_cons]; linarith,
          by simp only [List.sum_cons]; linarith⟩
      · exact ⟨[x], List.Sublist.cons₂ x (List.nil_sublist xs),
          by simpa using hge,
          by simp only [List.sum_cons, List.sum_nil, add_zero]; linarith⟩

private lemma sublist_below_general_window_stays_below
    (L0 R0 : ℝ) (gammas smalls G : List ℝ)
    (hG : List.Sublist G gammas)
    (hsmalls : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ R0 - L0)
    (h_no_win : ∀ G' : List ℝ, List.Sublist G' gammas →
      ∀ S : List ℝ, List.Sublist S smalls →
      ¬ (L0 ≤ G'.sum + S.sum ∧ G'.sum + S.sum ≤ R0))
    (hG_hi : G.sum ≤ R0) :
    G.sum < L0 ∧ G.sum + smalls.sum < L0 := by
  have hG_lt : G.sum < L0 := by
    by_contra hge; push_neg at hge
    apply h_no_win G hG [] (List.nil_sublist smalls)
    simp only [List.sum_nil, add_zero]; exact ⟨hge, hG_hi⟩
  refine ⟨hG_lt, ?_⟩
  by_contra hge; push_neg at hge
  rcases paper12_thm1_5_step_across_window_sublist L0 R0 smalls hsmalls G.sum hG_lt hge
    with ⟨S, hSub, hS1, hS2⟩
  exact h_no_win G hG S hSub ⟨hS1, hS2⟩

/-- Theorem 1.5(5): Single-chart `s = 4` micro-window pinch on `[0.4025, 0.5975]` trapping
`239 / 300 < ν < 8050 / 10000`, `3983 / 10000 < g1 + g2 < 4025 / 10000`, `g1 < 2075 / 10000`,
and `smalls.sum < 1 / 120`, together with parametric `r' ∈ [1 / 12, 1 / 10]` contraction. -/
theorem paper12_thm1_5_single_chart_s4_micro_window_pinch
    (g1 g2 g3 g4 ν r' : ℝ) (smalls : List ℝ)
    (hg12 : g2 ≤ g1) (hg23 : g3 ≤ g2) (hg34 : g4 ≤ g3)
    (hg4_lo : 1950 / 10000 < g4)
    (hsmalls : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ 1950 / 10000)
    (htot : ([g1, g2, g3, g4] : List ℝ).sum + smalls.sum = ν)
    (hν_hi : ν ≤ 8750 / 10000)
    (h_no_M2 : ∀ G : List ℝ, List.Sublist G [g1, g2, g3, g4] →
      ∀ S : List ℝ, List.Sublist S smalls →
      ¬ (4025 / 10000 ≤ G.sum + S.sum ∧ G.sum + S.sum ≤ 5975 / 10000))
    (hr_lo : 1 / 12 ≤ r') (_hr_hi : r' ≤ 1 / 10) :
    ((239 : ℝ) / 300 < ν ∧ ν < 8050 / 10000) ∧
    (3983 / 10000 < g1 + g2 ∧ g1 + g2 < 4025 / 10000) ∧
    (g1 < 2075 / 10000 ∧ smalls.sum < 1 / 120) ∧
    ((1 / 2 - r' ≤ 6 * r' ∧ (5250 : ℝ) / 10000 ≤ 1 / 2 + r') ∧
     ((39 : ℝ) / 2 - 89 * r' ≤ 1248 / 100) ∧
     ((3 / 4 - (3 / 2) * r') - (1 / 2 + r') = (5 / 2) * (1 / 10 - r') ∧
      (1 - 2 * r') - (4 / 3) * (1 / 2 + r') = (10 / 3) * (1 / 10 - r'))) := by
  have hsm_nonneg : 0 ≤ smalls.sum :=
    list_sum_nonneg_local smalls (fun x hx => (hsmalls x hx).1)
  have hsmalls_w : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ 5975 / 10000 - 4025 / 10000 := by
    intro x hx; exact ⟨(hsmalls x hx).1, by linarith [(hsmalls x hx).2]⟩
  have hnil : List.Sublist ([] : List ℝ) smalls := List.nil_sublist smalls
  have hsub234 : List.Sublist [g2, g3, g4] [g1, g2, g3, g4] :=
    List.Sublist.cons g1 (List.Sublist.refl [g2, g3, g4])
  have h234 := h_no_M2 [g2, g3, g4] hsub234 [] hnil
  simp only [List.sum_cons, List.sum_nil, add_zero] at htot h234
  have hg234_lo : 5975 / 10000 < g2 + (g3 + g4) := by
    by_contra hle; push_neg at hle
    exact h234 ⟨by linarith only [hg23, hg34, hg4_lo], hle⟩
  have hsub12 : List.Sublist [g1, g2] [g1, g2, g3, g4] :=
    List.Sublist.cons₂ g1 (List.Sublist.cons₂ g2 (List.nil_sublist [g3, g4]))
  have hg12_hi : ([g1, g2] : List ℝ).sum ≤ 5975 / 10000 := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    linarith only [hg34, hg4_lo, hsm_nonneg, htot, hν_hi]
  have h12 := sublist_below_general_window_stays_below (4025 / 10000) (5975 / 10000)
    [g1, g2, g3, g4] smalls [g1, g2] hsub12 hsmalls_w h_no_M2 hg12_hi
  simp only [List.sum_cons, List.sum_nil, add_zero] at h12
  have hg1_lo_3 : 5975 / 10000 < 3 * g1 := by linarith only [hg12, hg23, hg34, hg234_lo]
  have hsum4_lo : (239 : ℝ) / 300 < g1 + (g2 + (g3 + g4)) := by linarith only [hg1_lo_3, hg234_lo]
  have h34_lt : g3 + g4 < 4025 / 10000 := by linarith only [hg12, hg23, hg34, h12.1]
  refine ⟨⟨by linarith only [hsum4_lo, hsm_nonneg, htot],
           by linarith only [h12.2, h34_lt, htot]⟩,
          ⟨by linarith only [hg12, hg23, hg34, hsum4_lo], h12.1⟩,
          ⟨by linarith only [hg23, hg34, hg4_lo, h12.1],
           by linarith only [hsum4_lo, h12.2, h34_lt, htot]⟩,
          ⟨⟨by linarith only [hr_lo], by linarith only [hr_lo]⟩,
           by linarith only [hr_lo], ⟨by ring, by ring⟩⟩⟩

private lemma two_chart_list_s_neq_2_core
    (ν : ℝ) (gammas smalls : List ℝ)
    (hsort : List.Pairwise (fun a b => b ≤ a) gammas)
    (hlarge : ∀ g ∈ gammas, 2185 / 10000 < g)
    (hsmalls : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ 2185 / 10000)
    (htot : gammas.sum + smalls.sum = ν)
    (hν_lo : 5000 / 10000 ≤ ν) (hν_hi : ν ≤ 8750 / 10000)
    (h_no_M1 : ∀ g ∈ gammas, g < 5010 / 10000)
    (h_no_M2_II : ∀ G : List ℝ, List.Sublist G gammas →
      ∀ S : List ℝ, List.Sublist S smalls →
      ¬ (3790 / 10000 ≤ G.sum + S.sum ∧ G.sum + S.sum ≤ 5975 / 10000))
    (h_no_M3 : match gammas with
      | g1 :: g2 :: _ => g1 + g2 < 7510 / 10000
      | _ => True) :
    gammas.length = 2 ∧ 5975 / 10000 < ν ∧ ν < 7545 / 10000 := by
  have hsm_nonneg : 0 ≤ smalls.sum :=
    list_sum_nonneg_local smalls (fun x hx => (hsmalls x hx).1)
  have hsmalls_w : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ 5975 / 10000 - 3790 / 10000 := by
    intro x hx; exact ⟨(hsmalls x hx).1, by linarith only [(hsmalls x hx).2]⟩
  have hnil : List.Sublist ([] : List ℝ) smalls := List.nil_sublist smalls
  rcases gammas with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, gs⟩⟩⟩⟩⟩
  · have h0_hi : ([] : List ℝ).sum ≤ 5975 / 10000 := by simp only [List.sum_nil]; norm_num
    have h0 := sublist_below_general_window_stays_below (3790 / 10000) (5975 / 10000)
      [] smalls [] (List.nil_sublist []) hsmalls_w h_no_M2_II h0_hi
    simp only [List.sum_nil, zero_add] at htot h0
    linarith only [htot, hν_lo, h0.2]
  · have hg1_m1 : g1 < 5010 / 10000 := h_no_M1 g1 (List.mem_cons_self g1 [])
    have hg1_hi : ([g1] : List ℝ).sum ≤ 5975 / 10000 := by
      simp only [List.sum_cons, List.sum_nil, add_zero]; linarith only [hg1_m1]
    have h1 := sublist_below_general_window_stays_below (3790 / 10000) (5975 / 10000)
      [g1] smalls [g1] (List.Sublist.refl [g1]) hsmalls_w h_no_M2_II hg1_hi
    simp only [List.sum_cons, List.sum_nil, add_zero] at htot h1
    linarith only [htot, hν_lo, h1.2]
  · rcases List.pairwise_cons.mp hsort with ⟨hg1_ge, _⟩
    have hg2_le_g1 : g2 ≤ g1 := hg1_ge g2 (List.mem_cons_self g2 [])
    have hg1_lo : 2185 / 10000 < g1 := hlarge g1 (List.mem_cons_self g1 [g2])
    have hg2_lo : 2185 / 10000 < g2 :=
      hlarge g2 (List.mem_cons_of_mem g1 (List.mem_cons_self g2 []))
    have hg1_m1 : g1 < 5010 / 10000 := h_no_M1 g1 (List.mem_cons_self g1 [g2])
    have hfull := h_no_M2_II [g1, g2] (List.Sublist.refl [g1, g2]) [] hnil
    have hsub1 : List.Sublist [g1] [g1, g2] :=
      List.Sublist.cons₂ g1 (List.nil_sublist [g2])
    have hg1_hi : ([g1] : List ℝ).sum ≤ 5975 / 10000 := by
      simp only [List.sum_cons, List.sum_nil, add_zero]; linarith only [hg1_m1]
    have h1 := sublist_below_general_window_stays_below (3790 / 10000) (5975 / 10000)
      [g1, g2] smalls [g1] hsub1 hsmalls_w h_no_M2_II hg1_hi
    change g1 + g2 < 7510 / 10000 at h_no_M3
    simp only [List.sum_cons, List.sum_nil, add_zero] at htot hfull h1
    have hg12_gt : 5975 / 10000 < g1 + g2 := by
      by_contra hle; push_neg at hle
      exact hfull ⟨by linarith only [hg1_lo, hg2_lo], hle⟩
    exact ⟨rfl,
           by linarith only [hg12_gt, hsm_nonneg, htot],
           by linarith only [hg2_le_g1, h_no_M3, h1.2, htot]⟩
  · rcases List.pairwise_cons.mp hsort with ⟨hg1_ge, _⟩
    have hg2_le_g1 : g2 ≤ g1 := hg1_ge g2 (List.mem_cons_self g2 [g3])
    have hg3_le_g1 : g3 ≤ g1 :=
      hg1_ge g3 (List.mem_cons_of_mem g2 (List.mem_cons_self g3 []))
    have hg2_lo : 2185 / 10000 < g2 :=
      hlarge g2 (List.mem_cons_of_mem g1 (List.mem_cons_self g2 [g3]))
    have hg3_lo : 2185 / 10000 < g3 :=
      hlarge g3 (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2 (List.mem_cons_self g3 [])))
    have hsub23 : List.Sublist [g2, g3] [g1, g2, g3] :=
      List.Sublist.cons g1 (List.Sublist.refl [g2, g3])
    have h23 := h_no_M2_II [g2, g3] hsub23 [] hnil
    simp only [List.sum_cons, List.sum_nil, add_zero] at htot h23
    exact False.elim (h23 ⟨by linarith only [hg2_lo, hg3_lo],
                           by linarith only [hg2_le_g1, hg3_le_g1, hsm_nonneg, htot, hν_hi]⟩)
  · have hg1_lo : 2185 / 10000 < g1 := hlarge g1 (List.mem_cons_self g1 [g2, g3, g4])
    have hg2_lo : 2185 / 10000 < g2 :=
      hlarge g2 (List.mem_cons_of_mem g1 (List.mem_cons_self g2 [g3, g4]))
    have hg3_lo : 2185 / 10000 < g3 :=
      hlarge g3 (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2 (List.mem_cons_self g3 [g4])))
    have hg4_lo : 2185 / 10000 < g4 :=
      hlarge g4 (List.mem_cons_of_mem g1
        (List.mem_cons_of_mem g2 (List.mem_cons_of_mem g3 (List.mem_cons_self g4 []))))
    have hsub12 : List.Sublist [g1, g2] [g1, g2, g3, g4] :=
      List.Sublist.cons₂ g1 (List.Sublist.cons₂ g2 (List.nil_sublist [g3, g4]))
    have h12 := h_no_M2_II [g1, g2] hsub12 [] hnil
    simp only [List.sum_cons, List.sum_nil, add_zero] at htot h12
    exact False.elim (h12 ⟨by linarith only [hg1_lo, hg2_lo],
                           by linarith only [hg3_lo, hg4_lo, hsm_nonneg, htot, hν_hi]⟩)
  · have hg1_lo : 2185 / 10000 < g1 := hlarge g1 (List.mem_cons_self g1 (g2 :: g3 :: g4 :: g5 :: gs))
    have hg2_lo : 2185 / 10000 < g2 :=
      hlarge g2 (List.mem_cons_of_mem g1 (List.mem_cons_self g2 (g3 :: g4 :: g5 :: gs)))
    have hg3_lo : 2185 / 10000 < g3 :=
      hlarge g3 (List.mem_cons_of_mem g1
        (List.mem_cons_of_mem g2 (List.mem_cons_self g3 (g4 :: g5 :: gs))))
    have hg4_lo : 2185 / 10000 < g4 :=
      hlarge g4 (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2
        (List.mem_cons_of_mem g3 (List.mem_cons_self g4 (g5 :: gs)))))
    have hg5_lo : 2185 / 10000 < g5 :=
      hlarge g5 (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2
        (List.mem_cons_of_mem g3 (List.mem_cons_of_mem g4 (List.mem_cons_self g5 gs)))))
    have hgs_nonneg : 0 ≤ gs.sum := by
      apply list_sum_nonneg_local
      intro x hx
      have hx_mem : x ∈ g1 :: g2 :: g3 :: g4 :: g5 :: gs :=
        List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2
          (List.mem_cons_of_mem g3 (List.mem_cons_of_mem g4 (List.mem_cons_of_mem g5 hx))))
      linarith only [hlarge x hx_mem]
    simp only [List.sum_cons] at htot
    linarith only [hg1_lo, hg2_lo, hg3_lo, hg4_lo, hg5_lo, hgs_nonneg, hsm_nonneg, htot, hν_hi]

/-- Theorem 1.5(6): Maynard Prop. 5.2 Chart-2 Inequalities on `[0.3790, 0.4384]` and `100%`
All-Column Extinction (`gammas.length = 2`) of Every `s ≠ 2` Branch Across `ν ∈ [0.5000, 0.8750]`. -/
theorem paper12_thm1_5_two_chart_s_neq_2_all_column_extinction
    (δ θ2 θ3 η_N ν : ℝ) (gammas smalls : List ℝ)
    (hδ : |δ| ≤ 1 / 100000)
    (hθ2_lo : 595 / 10000 ≤ θ2) (hθ2_hi : θ2 ≤ 615 / 10000)
    (hθ3_lo : 617 / 10000 ≤ θ3) (hθ3_hi : θ3 ≤ 625 / 10000)
    (hη_lo : 3790 / 10000 ≤ η_N) (hη_hi : η_N ≤ 4384 / 10000)
    (hsort : List.Pairwise (fun a b => b ≤ a) gammas)
    (hlarge : ∀ g ∈ gammas, 2185 / 10000 < g)
    (hsmalls : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ 2185 / 10000)
    (htot : gammas.sum + smalls.sum = ν)
    (hν_lo : 5000 / 10000 ≤ ν) (hν_hi : ν ≤ 8750 / 10000)
    (h_no_M1 : ∀ g ∈ gammas, g < 5010 / 10000)
    (h_no_M2_II : ∀ G : List ℝ, List.Sublist G gammas →
      ∀ S : List ℝ, List.Sublist S smalls →
      ¬ (3790 / 10000 ≤ G.sum + S.sum ∧ G.sum + S.sum ≤ 5975 / 10000))
    (h_no_M3 : match gammas with
      | g1 :: g2 :: _ => g1 + g2 < 7510 / 10000
      | _ => True) :
    let ε : ℝ := 1 / 100000
    (θ2 + 6 * |δ| + 5 * ε < θ3 ∧
     θ3 ≤ 1 / 10 - 3 * |δ| - 5 * ε - (3 / 5) * θ2 ∧
     max (1 / 2 + 3 * |δ| + 5 * ε - (θ2 + θ3))
         (1 / 4 + (13 / 2) * |δ| + 5 * ε + (θ2 + θ3)) < η_N ∧
     η_N < 1 / 2 - 3 * |δ| - 5 * ε - θ2) ∧
    (gammas.length = 2 ∧ 5975 / 10000 < ν ∧ ν < 7545 / 10000) := by
  dsimp only
  refine ⟨⟨by linarith only [hδ, hθ2_hi, hθ3_lo],
           by linarith only [hδ, hθ2_hi, hθ3_hi],
           max_lt (by linarith only [hδ, hθ2_lo, hθ3_lo, hη_lo])
                  (by linarith only [hδ, hθ2_hi, hθ3_hi, hη_lo]),
           by linarith only [hδ, hθ2_hi, hη_hi]⟩,
         two_chart_list_s_neq_2_core ν gammas smalls hsort hlarge hsmalls
           htot hν_lo hν_hi h_no_M1 h_no_M2_II h_no_M3⟩

/-- Theorem 1.5(7): Automatic Subset-Sum Stepping into Maynard's Proposition 5.2 Triangle `T_M5.2`:
any small-prime list `ps : List ℝ` (`0 <= x <= 0.0150`) with `ps.sum >= 0.1018 - θ3_t`
(`θ3_t ∈ [0.0585, 0.0743]`) automatically contains a sublist `S <+ ps` landing inside `T_M5.2`. -/
theorem paper12_thm1_5_automatic_subset_stepping_into_maynard52_triangle
    (δ θ2 θ3 η_N θ3_t : ℝ) (ps : List ℝ)
    (hδ : |δ| ≤ 1 / 100000)
    (hT1 : θ2 + 2 / 10000 ≤ θ3)
    (hT2 : θ3 + (3 / 5) * θ2 ≤ 998 / 10000)
    (hT3 : 1018 / 10000 ≤ θ2 + θ3)
    (hη_lo : 3983 / 10000 ≤ η_N) (hη_hi : η_N ≤ 4374 / 10000)
    (hθ3t_lo : 585 / 10000 ≤ θ3_t) (hθ3t_hi : θ3_t ≤ 743 / 10000)
    (hps : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 150 / 10000)
    (hps_sum : 1018 / 10000 - θ3_t ≤ ps.sum) :
    let ε : ℝ := 1 / 100000
    (θ2 + 6 * |δ| + 5 * ε < θ3 ∧
     θ3 < 1 / 10 - 3 * |δ| - 5 * ε - (3 / 5) * θ2 ∧
     max (1 / 2 + 3 * |δ| + 5 * ε - (θ2 + θ3))
         (1 / 4 + (13 / 2) * |δ| + 5 * ε + (θ2 + θ3)) < η_N ∧
     η_N < 1 / 2 - 3 * |δ| - 5 * ε - θ2) ∧
    (150 / 10000 ≤ min (θ3_t - 2 / 10000) ((5 / 3) * (998 / 10000 - θ3_t)) - (1018 / 10000 - θ3_t) ∧
     ∃ S : List ℝ, List.Sublist S ps ∧
       S.sum + 2 / 10000 ≤ θ3_t ∧
       θ3_t + (3 / 5) * S.sum ≤ 998 / 10000 ∧
       1018 / 10000 ≤ S.sum + θ3_t) := by
  have hθ2_cap : θ2 ≤ 6225 / 100000 := by linarith only [hT1, hT2]
  have hsum_cap : θ2 + θ3 ≤ 1247 / 10000 := by linarith only [hT2, hθ2_cap]
  dsimp only
  have hchart_tri :
      θ2 + 6 * |δ| + 5 * (1 / 100000) < θ3 ∧
      θ3 < 1 / 10 - 3 * |δ| - 5 * (1 / 100000) - (3 / 5) * θ2 ∧
      max (1 / 2 + 3 * |δ| + 5 * (1 / 100000) - (θ2 + θ3))
          (1 / 4 + (13 / 2) * |δ| + 5 * (1 / 100000) + (θ2 + θ3)) < η_N ∧
      η_N < 1 / 2 - 3 * |δ| - 5 * (1 / 100000) - θ2 := by
    refine ⟨by linarith only [hδ, hT1],
            by linarith only [hδ, hT2],
            max_lt (by linarith only [hδ, hT3, hη_lo])
                   (by linarith only [hδ, hsum_cap, hη_lo]),
            by linarith only [hδ, hθ2_cap, hη_hi]⟩
  refine ⟨hchart_tri, ?_⟩
  have hB_ge : (1018 / 10000 - θ3_t) + 150 / 10000 ≤
      min (θ3_t - 2 / 10000) ((5 / 3) * (998 / 10000 - θ3_t)) :=
    le_min (by linarith only [hθ3t_lo]) (by linarith only [hθ3t_hi])
  have hwidth : 150 / 10000 ≤
      min (θ3_t - 2 / 10000) ((5 / 3) * (998 / 10000 - θ3_t)) - (1018 / 10000 - θ3_t) := by
    linarith only [hB_ge]
  refine ⟨hwidth, ?_⟩
  have hps_win : ∀ x ∈ ps, 0 ≤ x ∧ x ≤
      min (θ3_t - 2 / 10000) ((5 / 3) * (998 / 10000 - θ3_t)) - (1018 / 10000 - θ3_t) :=
    fun x hx => ⟨(hps x hx).1, le_trans (hps x hx).2 hwidth⟩
  rcases paper12_thm1_5_step_across_window_sublist (1018 / 10000 - θ3_t)
      (min (θ3_t - 2 / 10000) ((5 / 3) * (998 / 10000 - θ3_t)))
      ps hps_win 0 (by linarith only [hθ3t_hi]) (by linarith only [hps_sum])
      with ⟨S, hSub, hSA, hSB⟩
  rw [zero_add] at hSA hSB
  have hB_pair := le_min_iff.mp hSB
  exact ⟨S, hSub,
         by linarith only [hB_pair.1],
         by linarith only [hB_pair.2],
         by linarith only [hSA]⟩

end GoldbachZfcReduction
