import Mathlib.Tactic

namespace ECDLP.R294J0

/-- `j = 0` Weierstrass isomorphism `(x, y) |-> (u^2 * x, u^3 * y)` maps `y^2 = x^3 + b` to `y'^2 = x'^3 + u^6 * b`. -/
theorem j0_iso_curve_preserve {R : Type*} [CommRing R]
    (x y b u : R) (h : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  linear_combination u ^ 6 * h

end ECDLP.R294J0
