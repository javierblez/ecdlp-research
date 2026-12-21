import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R170_j0.1: Quadratic Twist Order Complementarity `#E + #E' = 2*(p + 1)`
Proves over any `CommRing R` that `(p + 1 - t) + (p + 1 + t) = 2 * (p + 1)`.
-/

theorem quad_twist_order_sum {R : Type*} [CommRing R] (p t : R) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring
