import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R204_j0_1

/-- Cyclic permutation symmetry (X, Y, Z) -> (Y, Z, X) of the Hessian cubic curve
    X^3 + Y^3 + Z^3 = 3*d*X*Y*Z over any CommRing. -/
theorem hessian_cyclic_sym {R : Type*} [CommRing R] (d X Y Z : R)
    (h : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z) :
    Y ^ 3 + Z ^ 3 + X ^ 3 = 3 * d * Y * Z * X := by
  linear_combination h

end R204_j0_1
