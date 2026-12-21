import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R149.3: General Short-Weierstrass Quadratic Twist Transfer
Over any commutative ring `R`, if `d * y^2 = x^3 + a*x + b`, then
`(d*x, d^2*y)` lies on the quadratic twist `Y^2 = X^3 + (a*d^2)*X + b*d^3`.
-/

theorem general_weierstrass_quad_twist {R : Type*} [CommRing R] (a b d x y : R)
    (htw : d * y ^ 2 = x ^ 3 + a * x + b) :
    (d ^ 2 * y) ^ 2 = (d * x) ^ 3 + (a * d ^ 2) * (d * x) + b * d ^ 3 := by
  calc (d ^ 2 * y) ^ 2 = d ^ 3 * (d * y ^ 2) := by ring
    _ = d ^ 3 * (x ^ 3 + a * x + b) := by rw [htw]
    _ = (d * x) ^ 3 + (a * d ^ 2) * (d * x) + b * d ^ 3 := by ring
