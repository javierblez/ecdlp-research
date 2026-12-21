import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R149.1: Universal Invalid-Curve b'-Family Membership
Over any commutative ring `R`, every affine pair `(x, y)` lies on the unique
short-Weierstrass curve `y^2 = x^3 + a*x + b'` with `b' = y^2 - x^3 - a*x`,
which shares identical `b`-independent group-law formulas with `E_{a, b}`.
-/

theorem invalid_curve_b_shift {R : Type*} [CommRing R] (a x y : R) :
    y ^ 2 = x ^ 3 + a * x + (y ^ 2 - x ^ 3 - a * x) := by
  ring
