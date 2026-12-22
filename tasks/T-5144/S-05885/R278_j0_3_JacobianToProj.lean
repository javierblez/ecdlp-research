import Mathlib.Tactic

namespace ECDLP.R278J0

/-- Exact embedding from j=0 Jacobian coordinates `Y^2 = X^3 + b * Z^6`
    to homogeneous projective coordinates `(X * Z : Y : Z^3)`. -/
theorem j0_jacobian_to_proj {R : Type*} [CommRing R]
    (X Y Z b : R)
    (hj : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    Y ^ 2 * Z ^ 3 = (X * Z) ^ 3 + b * (Z ^ 3) ^ 3 := by
  linear_combination Z ^ 3 * hj

end ECDLP.R278J0
