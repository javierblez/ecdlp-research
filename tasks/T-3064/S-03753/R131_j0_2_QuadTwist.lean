import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R131_j0.2: j=0 Quadratic Twist Transfer E_b -> E_{b*d^3}
Over any commutative ring `R`, if `d * y^2 = x^3 + b` then `(d*x, d^2*y)` lies
on the quadratic twist `Y^2 = X^3 + b * d^3`.
-/

theorem j0_quadratic_twist_transfer {R : Type*} [CommRing R] (b d x y : R)
    (h : d * y ^ 2 = x ^ 3 + b) :
    (d ^ 2 * y) ^ 2 = (d * x) ^ 3 + b * d ^ 3 := by
  calc (d ^ 2 * y) ^ 2 = d ^ 3 * (d * y ^ 2) := by ring
    _ = d ^ 3 * (x ^ 3 + b) := by rw [h]
    _ = (d * x) ^ 3 + b * d ^ 3 := by ring
