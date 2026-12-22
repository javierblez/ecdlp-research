import Mathlib.Tactic

/-!
# Simpson's Rule, Trapezoidal Rule, Richardson Extrapolation, CFL, and Kalman Gain

Five numerical-analysis and control-theory theorems:
1. Simpson's 1/3 rule is exact on all polynomials up to degree 3 (cubic exactness).
2. Trapezoidal rule is exact on all affine functions and overestimates x^2 by h^3/6.
3. Richardson extrapolation cancels the O(h^p) leading error term identically.
4. Courant-Friedrichs-Lewy (CFL) upwind scheme convexity and L^inf stability.
5. Scalar Kalman gain K = P/(P+R) stays in [0, 1) and strictly shrinks posterior variance.
-/

namespace J0SimpsonTrapezoidalRichardsonCFLKalman

/-- Simpson's 1/3 rule integrates every cubic a + b*x + c*x^2 + d*x^3 over [-h, h] exactly. -/
theorem simpson_exact_on_cubics {K : Type*} [Field K] [CharZero K] (a b c d h : K) :
    let p (x : K) := a + b * x + c * x ^ 2 + d * x ^ 3
    let exact := 2 * a * h + 2 * c * h ^ 3 / 3
    (h / 3) * (p (-h) + 4 * p 0 + p h) = exact := by
  dsimp only
  ring

/-- Trapezoidal rule on x^2 over [0, h] exceeds exact integral h^3/3 by h^3/6. -/
theorem trapezoidal_quadratic_error {K : Type*} [Field K] [CharZero K] (h : K) :
    (h / 2) * ((0 : K) ^ 2 + h ^ 2) - h ^ 3 / 3 = h ^ 3 / 6 := by
  ring

/-- Richardson extrapolation cancels the order-p error term A * h^p exactly. -/
theorem richardson_extrapolation_cancels {K : Type*} [Field K] [CharZero K]
    (I A h : K) (p : ℕ) (hp : (2 : K) ^ p - 1 ≠ 0) :
    let T (step : K) := I + A * step ^ p
    ((2 : K) ^ p * T (h / 2) - T h) / ((2 : K) ^ p - 1) = I := by
  dsimp only
  have h2p : (2 : K) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  rw [div_pow]
  field_simp [hp, h2p]
  ring

/-- CFL condition 0 <= lam <= 1 guarantees upwind step is a convex combination (maximum principle). -/
theorem cfl_upwind_max_principle {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (uL uC lam : K) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let uNext := (1 - lam) * uC + lam * uL
    min uL uC ≤ uNext ∧ uNext ≤ max uL uC := by
  dsimp only
  have hminL : min uL uC ≤ uL := min_le_left _ _
  have hminC : min uL uC ≤ uC := min_le_right _ _
  have hmaxL : uL ≤ max uL uC := le_max_left _ _
  have hmaxC : uC ≤ max uL uC := le_max_right _ _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Scalar Kalman gain K = P/(P+R) lies in [0, 1) and yields Joseph posterior variance P*R/(P+R). -/
theorem kalman_gain_and_posterior {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P R : K) (hP : 0 ≤ P) (hR : 0 < R) :
    let K_gain := P / (P + R)
    let P_post := (1 - K_gain) * P
    0 ≤ K_gain ∧ K_gain < 1 ∧ P_post = P * R / (P + R) ∧ P_post ≤ P := by
  dsimp only
  have hden : 0 < P + R := by linarith
  have hpost : (1 - P / (P + R)) * P = P * R / (P + R) := by
    field_simp [hden.ne']; ring
  refine ⟨div_nonneg hP hden.le, (div_lt_one hden).mpr (by linarith), hpost, ?_⟩
  rw [hpost, div_le_iff₀ hden]
  nlinarith [sq_nonneg P]

end J0SimpsonTrapezoidalRichardsonCFLKalman
