import Mathlib.Tactic.Ring

namespace R200_j0_3

/-- Jacobian point negation (X, Y, Z) -> (X, -Y, Z) preserves the j=0 curve
    equation Y^2 = X^3 + b*Z^6 over any CommRing. -/
theorem jacobian_j0_neg_on_curve {R : Type*} [CommRing R] (b X Y Z : R)
    (hcurve : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (-Y) ^ 2 = X ^ 3 + b * Z ^ 6 := by
  rw [← hcurve]
  ring

end R200_j0_3
