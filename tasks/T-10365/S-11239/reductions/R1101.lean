-- Lean 4 formalization: ECDLP.R1101.H1
-- Cheon Auxiliary-Input r^(1/4) AM-GM Lower Bound
--
-- Proves: (T1 + T2)^4 >= 16 * r
--   given d >= 1, T1^2 >= d, d * T2^2 >= r   (all over Nat)
--
-- Proof sketch:
--   1. T1^2 * T2^2 >= d * T2^2 >= r            (multiply T1^2 >= d by T2^2, transitivity)
--   2. (T1 + T2)^2 >= 4 * T1 * T2              (AM-GM: (T1 - T2)^2 >= 0)
--   3. (T1 + T2)^4 >= (4 * T1 * T2)^2 = 16 * T1^2 * T2^2 >= 16 * r
--
-- This establishes that even when an auxiliary d-SDH point [n^d]P is supplied,
-- Cheon's two-stage BSGS/Pollard-rho decomposition needs Omega(r^(1/4)) total
-- group operations, since minimizing T1 + T2 subject to the constraints gives
-- T1 + T2 >= 2 * r^(1/4), tight near d ~= sqrt(r).

import Mathlib

open Int

/-- Cheon two-stage AM-GM lower bound (ECDLP.R1101.H1).

For any prime subgroup order `r`, divisor `d ≥ 1` of `r - 1`, and Cheon
two-stage work parameters `T₁, T₂ : ℕ` satisfying `T₁² ≥ d` and `d * T₂² ≥ r`,
prove the exact AM-GM lower bound `(T₁ + T₂)⁴ ≥ 16 * r`.

This shows that even with an auxiliary `d`-SDH point `[n^d]P`, Cheon's
two-stage BSGS/Pollard-rho decomposition needs Ω(r^(1/4)) total group
operations, since minimizing `T₁ + T₂` subject to the constraints gives
`T₁ + T₂ ≥ 2 * r^(1/4)`, tight near `d ≈ √r`. -/
theorem H1 (r d T1 T2 : ℕ)
  (hd : 1 ≤ d)
  (hT1sq : T1 ^ 2 ≥ d)
  (hT2sq : d * T2 ^ 2 ≥ r) :
  (T1 + T2) ^ 4 ≥ 16 * r := by
  have h : (16 : ℤ) * ↑r ≤ ↑((T1 + T2 : ℕ) ^ 4) := by
    have h₁ : (↑T1 : ℤ) ^ 2 ≥ ↑d := by exact_mod_cast hT1sq
    have h₂ : (↑d : ℤ) * ↑T2 ^ 2 ≥ ↑r := by exact_mod_cast hT2sq

    -- 1. T1² * T2² >= d * T2² >= r   (work over ℤ)
    have h₃ : (↑T1 : ℤ) ^ 2 * ↑T2 ^ 2 ≥ ↑r := by
      nlinarith [h₁, h₂]

    -- 2. (T1 + T2)² >= 4 * T1 * T2   (AM-GM via (T1 - T2)² >= 0)
    have h₄ : (↑T1 + ↑T2 : ℤ) ^ 2 ≥ 4 * ↑T1 * ↑T2 := by
      have h₄₁ : 0 ≤ (↑T1 - ↑T2 : ℤ) ^ 2 := sq_nonneg _
      nlinarith [h₄₁]

    -- 3. (T1 + T2)⁴ >= (4 * T1 * T2)²  (difference of squares: both factors non-negative)
    have h₅ : (↑T1 + ↑T2 : ℤ) ^ 4 ≥ (4 * ↑T1 * ↑T2 : ℤ) ^ 2 := by
      have h₅₁ : 0 ≤ (↑T1 + ↑T2 : ℤ) ^ 2 - 4 * ↑T1 * ↑T2 := by linarith [h₄]
      have h₅₂ : 0 ≤ (↑T1 + ↑T2 : ℤ) ^ 2 + 4 * ↑T1 * ↑T2 := by positivity
      have h₅₃ : 0 ≤ ((↑T1 + ↑T2 : ℤ) ^ 2 - 4 * ↑T1 * ↑T2) * ((↑T1 + ↑T2 : ℤ) ^ 2 + 4 * ↑T1 * ↑T2) := by
        exact Int.mul_nonneg h₅₁ h₅₂
      have h₅₄ : (↑T1 + ↑T2 : ℤ) ^ 4 - (4 * ↑T1 * ↑T2 : ℤ) ^ 2 = ((↑T1 + ↑T2 : ℤ) ^ 2 - 4 * ↑T1 * ↑T2) * ((↑T1 + ↑T2 : ℤ) ^ 2 + 4 * ↑T1 * ↑T2) := by ring
      linarith

    -- (4 * T1 * T2)² = 16 * T1² * T2² >= 16 * r
    have h₆ : (4 * ↑T1 * ↑T2 : ℤ) ^ 2 = (16 : ℤ) * ↑T1 ^ 2 * ↑T2 ^ 2 := by ring
    have h₇ : (16 : ℤ) * ↑T1 ^ 2 * ↑T2 ^ 2 ≥ (16 : ℤ) * ↑r := by
      nlinarith [h₃]
    calc
      (16 : ℤ) * ↑r ≤ (16 : ℤ) * ↑T1 ^ 2 * ↑T2 ^ 2 := by linarith
      _ = (4 * ↑T1 * ↑T2 : ℤ) ^ 2 := by linarith
      _ ≤ (↑T1 + ↑T2 : ℤ) ^ 4 := by linarith
      _ = ↑((T1 + T2 : ℕ) ^ 4) := by norm_cast

  -- cast the result back to Nat
  have h₂ : (16 : ℕ) * r ≤ (T1 + T2 : ℕ) ^ 4 := by
    exact Nat.cast_le.mp h
  linarith
