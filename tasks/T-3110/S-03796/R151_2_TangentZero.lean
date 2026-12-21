import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R151.2: Miller Tangent Line-Function Vanishing & Reflection Value
Over any commutative ring `R`, `t(X, Y) = 2*y*(Y - y) - (3*x^2 + a)*(X - x)`
vanishes at `(x, y)` and evaluates to `-4 * y^2` at `(x, -y)`.
-/

theorem miller_tangent_vanishes_at_base {R : Type*} [CommRing R] (a x y : R) :
    (2 * y * (y - y) - (3 * x ^ 2 + a) * (x - x) = 0) ∧
    (2 * y * (-y - y) - (3 * x ^ 2 + a) * (x - x) = -4 * y ^ 2) := by
  exact ⟨by ring, by ring⟩
