import Mathlib.Tactic

namespace ECDLP.R278J0

/-- Homogeneous projective scaling invariance of the j=0 Weierstrass curve
    `Y^2 * Z = X^3 + b * Z^3` under `(X, Y, Z) |-> (t*X, t*Y, t*Z)`. -/
theorem j0_proj_scale_inv {R : Type*} [CommRing R]
    (X Y Z b t : R)
    (hp : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (t * Y) ^ 2 * (t * Z) = (t * X) ^ 3 + b * (t * Z) ^ 3 := by
  linear_combination t ^ 3 * hp

end ECDLP.R278J0
