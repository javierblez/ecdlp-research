import Mathlib

namespace R92_2_ProjectiveJ0

/-- Homogeneous projective `j = 0` curve scaling invariance over any `CommRing`:
if `Y^2 * Z = X^3 + b * Z^3`, then `(t * Y)^2 * (t * Z) = (t * X)^3 + b * (t * Z)^3`. -/
theorem projective_j0_scale_invariance {R : Type*} [CommRing R] (b X Y Z t : R)
    (hon : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (t * Y) ^ 2 * (t * Z) = (t * X) ^ 3 + b * (t * Z) ^ 3 := by
  linear_combination t ^ 3 * hon

/-- Jacobian projective `j = 0` curve scaling invariance (`(t^2*X, t^3*Y, t*Z)` on `Y^2 = X^3 + b*Z^6`). -/
theorem jacobian_j0_scale_invariance {R : Type*} [CommRing R] (b X Y Z t : R)
    (hon : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (t ^ 3 * Y) ^ 2 = (t ^ 2 * X) ^ 3 + b * (t * Z) ^ 6 := by
  linear_combination t ^ 6 * hon

end R92_2_ProjectiveJ0
