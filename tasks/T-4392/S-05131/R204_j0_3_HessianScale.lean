import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R204_j0_3

/-- Projective scaling invariance (u*X, u*Y, u*Z) of the Hessian cubic curve
    X^3 + Y^3 + Z^3 = 3*d*X*Y*Z over any CommRing. -/
theorem hessian_proj_scale {R : Type*} [CommRing R] (d X Y Z u : R)
    (h : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z) :
    (u * X) ^ 3 + (u * Y) ^ 3 + (u * Z) ^ 3 = 3 * d * (u * X) * (u * Y) * (u * Z) := by
  linear_combination u ^ 3 * h

end R204_j0_3
