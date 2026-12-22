import Mathlib.Tactic

/-!
# Bernstein Polynomials, Cubic Hermite Spline, B-Spline, and Catmull-Rom

Five CAGD and spline-theory theorems:
1. Degree-2 and degree-3 Bernstein partition of unity.
2. Quadratic Bezier/Bernstein convex hull property.
3. Cubic Hermite basis endpoint interpolation identities.
4. Uniform cubic B-spline basis sum = 1.
5. Catmull-Rom midpoint constant invariance.
-/

namespace BernsteinBSplineHermiteCatmull

/-- Degree-2 and degree-3 Bernstein basis sum to 1. -/
theorem bernstein_unity {K : Type*} [CommRing K] (t : K) :
    ((1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2 = 1) ∧
    ((1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1) :=
  ⟨by ring, by ring⟩

/-- Quadratic Bezier curve stays inside [lo, hi] if all control points do. -/
theorem bezier_quad_hull {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (t p0 p1 p2 lo hi : K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : lo ≤ p0 ∧ p0 ≤ hi) (h1 : lo ≤ p1 ∧ p1 ≤ hi) (h2 : lo ≤ p2 ∧ p2 ≤ hi) :
    lo ≤ (1 - t) ^ 2 * p0 + 2 * t * (1 - t) * p1 + t ^ 2 * p2 ∧
    (1 - t) ^ 2 * p0 + 2 * t * (1 - t) * p1 + t ^ 2 * p2 ≤ hi := by
  have bw0 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  have bw1 : 0 ≤ 2 * t * (1 - t) := by nlinarith
  have bw2 : 0 ≤ t ^ 2 := sq_nonneg _
  have hsum : (1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2 = 1 := by ring
  constructor
  · have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0.1 bw0)
      (mul_le_mul_of_nonneg_left h1.1 bw1)) (mul_le_mul_of_nonneg_left h2.1 bw2)
    linarith [show (1 - t) ^ 2 * lo + 2 * t * (1 - t) * lo + t ^ 2 * lo = lo by
      linear_combination lo * hsum]
  · have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0.2 bw0)
      (mul_le_mul_of_nonneg_left h1.2 bw1)) (mul_le_mul_of_nonneg_left h2.2 bw2)
    linarith [show (1 - t) ^ 2 * hi + 2 * t * (1 - t) * hi + t ^ 2 * hi = hi by
      linear_combination hi * hsum]

/-- Cubic Hermite basis endpoint interpolation table. -/
theorem hermite_endpoints {K : Type*} [CommRing K] :
    (2 * (0 : K) ^ 3 - 3 * 0 ^ 2 + 1 = 1) ∧
    (2 * (1 : K) ^ 3 - 3 * 1 ^ 2 + 1 = 0) ∧
    (-2 * (0 : K) ^ 3 + 3 * 0 ^ 2 = 0) ∧
    (-2 * (1 : K) ^ 3 + 3 * 1 ^ 2 = 1) :=
  ⟨by ring, by ring, by ring, by ring⟩

/-- Uniform cubic B-spline basis partition of unity. -/
theorem bspline_unity {K : Type*} [Field K] [CharZero K] (t : K) :
    ((1 - t) ^ 3 / 6) + ((3 * t ^ 3 - 6 * t ^ 2 + 4) / 6) +
      ((-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6) + (t ^ 3 / 6) = 1 := by
  ring

/-- Catmull-Rom spline midpoint preserves constant values. -/
theorem catmull_rom_const {K : Type*} [Field K] [CharZero K] (c : K) :
    (-c + 9 * c + 9 * c - c) / 16 = c := by
  ring

end BernsteinBSplineHermiteCatmull
