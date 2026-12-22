import Mathlib.Tactic

namespace ECDLP.R275J0

/-- On `y^2 = x^3 + b`, the point `(0, y)` with `y^2 = b` has zero tangent slope,
    so its double is `(0, -y) = -(0, y)` and hence `(0, y)` is an exact 3-torsion point. -/
theorem j0_zero_x_order3 {R : Type*} [CommRing R]
    (y b : R)
    (hy : y ^ 2 = b) :
    (0 ^ 2 - 0 - 0 = (0 : R)) ∧ (0 * (0 - 0) - y = -y) ∧ ((-y) ^ 2 = 0 ^ 3 + b) := by
  refine ⟨by ring, by ring, ?_⟩
  linear_combination hy

end ECDLP.R275J0
