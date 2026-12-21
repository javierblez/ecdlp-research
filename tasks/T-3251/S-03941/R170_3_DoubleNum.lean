import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R170.3: Doubling x([2]P) Numerator Identity
Over any commutative ring `R`,
`(3*x^2 + a)^2 - 8*x*(x^3 + a*x + b) = x^4 - 2*a*x^2 - 8*b*x + a^2`.
-/

theorem doubling_x_numerator {R : Type*} [CommRing R] (a b x : R) :
    (3 * x ^ 2 + a) ^ 2 - 8 * x * (x ^ 3 + a * x + b) =
    x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2 := by
  ring
