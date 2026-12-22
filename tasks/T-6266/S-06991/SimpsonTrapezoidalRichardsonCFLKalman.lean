import Mathlib.Tactic

/-!
# Simpson's Rule, Trapezoidal Error, Richardson Extrapolation, CFL, and Kalman Gain

Five numerical-analysis and estimation theorems:
1. Simpson's 1/3 rule exactness on all cubic polynomials over [-h, h].
2. Trapezoidal rule error h^3/6 on x^2 over [0, h].
3. Richardson extrapolation exact order-p cancellation.
4. CFL upwind scheme discrete maximum principle.
5. Scalar Kalman gain [0, 1) bounds and variance contraction.
-/

namespace SimpsonTrapezoidalRichardsonCFLKalman

/-- Simpson's 1/3 rule integrates every cubic over [-h, h] exactly. -/
theorem simpson_cubic_exact {K : Type*} [Field K] [CharZero K] (a b c d h : K) :
    (h / 3) * ((a + b * (-h) + c * (-h) ^ 2 + d * (-h) ^ 3) +
      4 * a + (a + b * h + c * h ^ 2 + d * h ^ 3)) =
    2 * a * h + 2 * c * h ^ 3 / 3 := by
  ring

/-- Trapezoidal rule overestimate on x^2 over [0, h] equals h^3 / 6. -/
theorem trapezoidal_error_cubic {K : Type*} [Field K] [CharZero K] (h : K) :
    (h / 2) * ((0 : K) ^ 2 + h ^ 2) - h ^ 3 / 3 = h ^ 3 / 6 := by
  ring

/-- Richardson extrapolation eliminates leading O(h^p) error term. -/
theorem richardson_cancels_error {K : Type*} [Field K] [CharZero K]
    (I A h : K) (p : ℕ) (hp : (2 : K) ^ p - 1 ≠ 0) :
    ((2 : K) ^ p * (I + A * (h / 2) ^ p) - (I + A * h ^ p)) / ((2 : K) ^ p - 1) = I := by
  have h2p : (2 : K) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  rw [div_pow]
  field_simp [hp, h2p]
  ring

/-- CFL upwind convexity preserves min/max bounds. -/
theorem cfl_max_principle {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (uL uC lam : K) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min uL uC ≤ (1 - lam) * uC + lam * uL ∧ (1 - lam) * uC + lam * uL ≤ max uL uC := by
  have hminL : min uL uC ≤ uL := min_le_left _ _
  have hminC : min uL uC ≤ uC := min_le_right _ _
  have hmaxL : uL ≤ max uL uC := le_max_left _ _
  have hmaxC : uC ≤ max uL uC := le_max_right _ _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Scalar Kalman gain lies in [0, 1) and contracts variance to P*R/(P+R). -/
theorem kalman_posterior_shrink {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P R : K) (hP : 0 ≤ P) (hR : 0 < R) :
    0 ≤ P / (P + R) ∧ P / (P + R) < 1 ∧
    (1 - P / (P + R)) * P = P * R / (P + R) ∧
    P * R / (P + R) ≤ P := by
  have hd : 0 < P + R := by linarith
  refine ⟨div_nonneg hP hd.le, (div_lt_one hd).mpr (by linarith), by field_simp [hd.ne']; ring, ?_⟩
  rw [div_le_iff₀ hd]
  nlinarith [sq_nonneg P]

end SimpsonTrapezoidalRichardsonCFLKalman
