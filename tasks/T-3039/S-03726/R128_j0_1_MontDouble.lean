import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R128.1: Montgomery x-Only Doubling Algebraic Identity
Over any commutative ring `R`, for `B * y^2 = x^3 + A * x^2 + x`, multiplying `x([2]P) = B * lam^2 - A - 2*x`
by `4 * B * y^2` yields `(3*x^2 + 2*A*x + 1)^2 - 4*(A + 2*x)*(B*y^2) = (x^2 - 1)^2`,
proving `x([2]P) = (x^2 - 1)^2 / (4 * x * (x^2 + A*x + 1))` is completely independent of `y` and `B`.
-/

theorem montgomery_x_only_doubling
    {R : Type*} [CommRing R] (A B x y : R)
    (hE : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (3 * x ^ 2 + 2 * A * x + 1) ^ 2 - 4 * (A + 2 * x) * (B * y ^ 2) = (x ^ 2 - 1) ^ 2 := by
  rw [hE]
  ring
