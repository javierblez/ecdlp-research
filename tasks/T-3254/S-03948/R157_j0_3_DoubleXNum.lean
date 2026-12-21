import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R157_j0.3: j=0 Doubling x-Coordinate Numerator Identity
Over any commutative ring `R`, `(3 * x^2)^2 - 8 * x * (x^3 + b) = x * (x^3 - 8 * b)`.
-/

theorem j0_doubling_x_num {R : Type*} [CommRing R] (b x : R) :
    (3 * x ^ 2) ^ 2 - 8 * x * (x ^ 3 + b) = x * (x ^ 3 - 8 * b) := by
  ring
