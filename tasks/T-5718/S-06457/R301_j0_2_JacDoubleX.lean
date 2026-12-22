import Mathlib.Tactic

namespace ECDLP.R301J0

/-- Equivalence of Jacobian `X3 = (3*X^2)^2 - 8*X*Y^2` with affine doubling slope `2*Y*L = 3*X^2`. -/
theorem j0_jac_double_x {R : Type*} [CommRing R]
    (X Y L : R) (hL : 2 * Y * L = 3 * X ^ 2) :
    (2 * Y) ^ 2 * (L ^ 2 - 2 * X) = (3 * X ^ 2) ^ 2 - 8 * X * Y ^ 2 := by
  linear_combination (2 * Y * L + 3 * X ^ 2) * hL

end ECDLP.R301J0
