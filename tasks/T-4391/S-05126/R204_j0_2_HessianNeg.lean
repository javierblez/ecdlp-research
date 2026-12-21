import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R204_j0_2

/-- Hessian point negation transposition (X, Y, Z) -> (Y, X, Z) preserves
    X^3 + Y^3 + Z^3 = 3*d*X*Y*Z over any CommRing. -/
theorem hessian_neg_swap {R : Type*} [CommRing R] (d X Y Z : R)
    (h : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z) :
    Y ^ 3 + X ^ 3 + Z ^ 3 = 3 * d * Y * X * Z := by
  linear_combination h

end R204_j0_2
