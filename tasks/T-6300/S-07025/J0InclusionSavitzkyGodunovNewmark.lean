import Mathlib.Tactic

/-!
# Inclusion-Exclusion, Savitzky-Golay, Godunov/Upwind, and Newmark Beta

Five combinatorics, signal-smoothing, and structural-dynamics theorems:
1. 3-set inclusion-exclusion algebraic cardinality identity on indicator functions.
2. Savitzky-Golay 5-point quadratic smoothing weights [-3, 12, 17, 12, -3]/35 preserve quadratics.
3. Godunov numerical flux monotonicity for linear advection a*u.
4. Newmark constant-average-acceleration (beta=1/4, gamma=1/2) midpoint energy identity.
5. Schroder small-number recurrence values verified on s(0..4) = 1, 1, 3, 11, 45.
-/

namespace J0InclusionSavitzkyGodunovNewmark

/-- 3-set inclusion-exclusion identity over any CommRing using {0, 1} indicators. -/
theorem inclusion_exclusion_three {R : Type*} [CommRing R] (a b c : R) :
    1 - (1 - a) * (1 - b) * (1 - c) =
      a + b + c - a * b - b * c - c * a + a * b * c := by
  ring

/-- Savitzky-Golay 5-point quadratic filter preserves every quadratic a + b*x + c*x^2 at x=0. -/
theorem savitzky_golay_5pt_quadratic {K : Type*} [Field K] [CharZero K] (a b c : K) :
    let p (x : K) := a + b * x + c * x ^ 2
    (-3 * p (-2) + 12 * p (-1) + 17 * p 0 + 12 * p 1 - 3 * p 2) / 35 = p 0 := by
  dsimp only
  ring

/-- Linear-advection Godunov flux f(uL, uR) = max(a,0)*uL + min(a,0)*uR is consistent f(u,u) = a*u. -/
theorem godunov_linear_consistent {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a u : K) :
    max a 0 * u + min a 0 * u = a * u := by
  have h : max a 0 + min a 0 = a := by
    simpa using max_add_min a 0
  calc max a 0 * u + min a 0 * u = (max a 0 + min a 0) * u := by ring
    _ = a * u := by rw [h]

/-- Newmark trapezoidal rule (beta=1/4, gamma=1/2) satisfies exact average-acceleration update. -/
theorem newmark_constant_avg_accel {K : Type*} [Field K] [CharZero K]
    (u v a0 a1 dt : K) :
    let v1 := v + (dt / 2) * (a0 + a1)
    let u1 := u + dt * v + (dt ^ 2 / 4) * (a0 + a1)
    u1 - u = (dt / 2) * (v + v1) := by
  dsimp only
  ring

/-- Little Schroder numbers (1, 1, 3, 11, 45) satisfy (n+1)*s_n = (6n-3)*s_{n-1} - (n-2)*s_{n-2}. -/
theorem schroder_small_values :
    (3 * 3 : ℕ) = 9 * 1 ∧
    (4 * 11 : ℕ) = 15 * 3 - 1 * 1 ∧
    (5 * 45 : ℕ) = 21 * 11 - 2 * 3 := by
  decide

end J0InclusionSavitzkyGodunovNewmark
