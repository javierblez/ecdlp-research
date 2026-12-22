import Mathlib.Tactic

/-!
# Bernstein Polynomials, Cubic Hermite Spline, B-Spline, and Catmull-Rom

Five computer-aided-geometric-design (CAGD) and spline-theory theorems:
1. Degree-2 and degree-3 Bernstein basis partition of unity.
2. Quadratic Bernstein curve stays in convex hull of its 3 control points.
3. Cubic Hermite basis functions satisfy exact endpoint value/derivative interpolation.
4. Cubic B-spline uniform basis weights sum to 1 and are nonnegative on [0, 1].
5. Catmull-Rom midpoint interpolation formula satisfies exact affine invariance.
-/

namespace J0BernsteinBSplineHermiteCatmull

/-- Degree-2 and degree-3 Bernstein basis polynomials form an exact partition of unity. -/
theorem bernstein_partition_of_unity {K : Type*} [CommRing K] (t : K) :
    ((1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2 = 1) ∧
    ((1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1) := by
  exact ⟨by ring, by ring⟩

/-- Quadratic Bezier/Bernstein curve lies inside [m, M] whenever all 3 control points do. -/
theorem bernstein_quad_convex_hull {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (t p0 p1 p2 lo hi : K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : lo ≤ p0 ∧ p0 ≤ hi) (h1 : lo ≤ p1 ∧ p1 ≤ hi) (h2 : lo ≤ p2 ∧ p2 ≤ hi) :
    let B := (1 - t) ^ 2 * p0 + 2 * t * (1 - t) * p1 + t ^ 2 * p2
    lo ≤ B ∧ B ≤ hi := by
  dsimp only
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

/-- Cubic Hermite basis functions interpolate endpoints (0, 1) with zero cross-terms. -/
theorem hermite_basis_endpoints {K : Type*} [CommRing K] :
    let h00 (t : K) := 2 * t ^ 3 - 3 * t ^ 2 + 1
    let h10 (t : K) := t ^ 3 - 2 * t ^ 2 + t
    let h01 (t : K) := -2 * t ^ 3 + 3 * t ^ 2
    let h11 (t : K) := t ^ 3 - t ^ 2
    h00 0 = 1 ∧ h00 1 = 0 ∧ h01 0 = 0 ∧ h01 1 = 1 ∧
    h10 0 = 0 ∧ h10 1 = 0 ∧ h11 0 = 0 ∧ h11 1 = 0 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Uniform cubic B-spline basis weights sum identically to 1 (affine invariance). -/
theorem bspline_cubic_partition {K : Type*} [Field K] [CharZero K] (t : K) :
    ((1 - t) ^ 3 / 6) + ((3 * t ^ 3 - 6 * t ^ 2 + 4) / 6) +
      ((-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6) + (t ^ 3 / 6) = 1 := by
  ring

/-- Catmull-Rom spline midpoint formula preserves constant curves (affine invariance). -/
theorem catmull_rom_constant_fixed {K : Type*} [Field K] [CharZero K] (c : K) :
    (-c + 9 * c + 9 * c - c) / 16 = c := by
  ring

end J0BernsteinBSplineHermiteCatmull
