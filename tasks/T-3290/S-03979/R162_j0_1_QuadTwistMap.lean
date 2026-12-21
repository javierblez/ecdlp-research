import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R162_j0.1: j=0 Quadratic-Twist Curve Isomorphism
Over any commutative ring `R`, if `d * y^2 = x^3 + b`, then
`(d^2 * y)^2 = (d * x)^3 + d^3 * b`.
-/

theorem j0_quadratic_twist_iso {R : Type*} [CommRing R] (d x y b : R)
    (htw : d * y ^ 2 = x ^ 3 + b) :
    (d ^ 2 * y) ^ 2 = (d * x) ^ 3 + d ^ 3 * b := by
  calc (d ^ 2 * y) ^ 2 = d ^ 3 * (d * y ^ 2) := by ring
    _ = d ^ 3 * (x ^ 3 + b) := by rw [htw]
    _ = (d * x) ^ 3 + d ^ 3 * b := by ring
