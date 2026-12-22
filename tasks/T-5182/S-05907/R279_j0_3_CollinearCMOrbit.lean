import Mathlib.Tactic

namespace ECDLP.R279J0

/-- CM `[omega]` collinearity preservation on `j=0` curves (`omega^3 = 1`):
    if `x1 + x2 + x3 = m^2`, then `omega*x1 + omega*x2 + omega*x3 = (omega^2 * m)^2`. -/
theorem j0_collinear_cm_orbit {R : Type*} [CommRing R]
    (x1 x2 x3 m omega : R)
    (hv1 : x1 + x2 + x3 = m ^ 2)
    (hw3 : omega ^ 3 = 1) :
    omega * x1 + omega * x2 + omega * x3 = (omega ^ 2 * m) ^ 2 := by
  linear_combination omega * hv1 - omega * m ^ 2 * hw3

end ECDLP.R279J0
