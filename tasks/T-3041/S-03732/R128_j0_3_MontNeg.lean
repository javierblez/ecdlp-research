import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R128.3: Montgomery Curve Negation x-Coordinate Invariance
Over any commutative ring `R`, if `(x, y)` lies on `B * y^2 = x^3 + A * x^2 + x`,
then `(x, -y)` also lies on the curve with identical x-coordinate.
-/

theorem montgomery_negation_x_inv
    {R : Type*} [CommRing R] (A B x y : R)
    (hE : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    B * (-y) ^ 2 = x ^ 3 + A * x ^ 2 + x := by
  calc B * (-y) ^ 2 = B * y ^ 2 := by ring
    _ = x ^ 3 + A * x ^ 2 + x := hE
