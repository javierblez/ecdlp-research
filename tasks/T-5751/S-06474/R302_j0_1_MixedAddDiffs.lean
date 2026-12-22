import Mathlib.Tactic

namespace ECDLP.R302J0

/-- Jacobian-Affine mixed addition difference scaling `H = (x2 - x1)*Z1^2` and `R = (y2 - y1)*Z1^3`. -/
theorem j0_mixed_add_diffs {R : Type*} [CommRing R]
    (x1 y1 x2 y2 Z1 : R) :
    (x2 * Z1 ^ 2 - x1 * Z1 ^ 2 = (x2 - x1) * Z1 ^ 2) ∧
    (y2 * Z1 ^ 3 - y1 * Z1 ^ 3 = (y2 - y1) * Z1 ^ 3) := by
  constructor <;> ring

end ECDLP.R302J0
