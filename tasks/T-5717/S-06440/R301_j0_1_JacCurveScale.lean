import Mathlib.Tactic

namespace ECDLP.R301J0

/-- Homogeneous Jacobian coordinate scaling `(X, Y, Z) |-> (k^2*X, k^3*Y, k*Z)` preserves `Y^2 = X^3 + b*Z^6`. -/
theorem j0_jac_curve_scale {R : Type*} [CommRing R]
    (X Y Z b k : R) (h : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 + b * (k * Z) ^ 6 := by
  linear_combination k ^ 6 * h

end ECDLP.R301J0
