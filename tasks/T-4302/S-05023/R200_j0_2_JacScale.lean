import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R200_j0_2

/-- Jacobian projective equivalence scaling (X, Y, Z) -> (u^2*X, u^3*Y, u*Z)
    preserves the j=0 curve equation Y^2 = X^3 + b*Z^6 over any CommRing. -/
theorem jacobian_j0_scale_invariant {R : Type*} [CommRing R] (b X Y Z u : R)
    (hcurve : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (u ^ 3 * Y) ^ 2 = (u ^ 2 * X) ^ 3 + b * (u * Z) ^ 6 := by
  linear_combination u ^ 6 * hcurve

end R200_j0_2
