import Mathlib.Tactic

namespace ECDLP.R303J0

/-- Projective coordinate homogeneous scaling `(X, Y, Z) |-> (k*X, k*Y, k*Z)` preserves `Y^2*Z = X^3 + b*Z^3`. -/
theorem j0_proj_curve_scale {R : Type*} [CommRing R]
    (X Y Z b k : R) (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (k * Y) ^ 2 * (k * Z) = (k * X) ^ 3 + b * (k * Z) ^ 3 := by
  linear_combination k ^ 3 * h

end ECDLP.R303J0
