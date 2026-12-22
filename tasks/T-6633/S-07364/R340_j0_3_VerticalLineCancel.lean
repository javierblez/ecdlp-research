import Mathlib.Tactic

namespace ECDLP.R340J0

/-- Exact vertical-line divisor symmetry on `y^2 = x^3 + b`: `(x, y)` and `(x, -y)` share the same curve equation. -/
theorem j0_miller_vertical_symm {R : Type*} [CommRing R] (x y b : R) :
    y ^ 2 - (x ^ 3 + b) = (-y) ^ 2 - (x ^ 3 + b) := by
  ring

end ECDLP.R340J0
