import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R170.1: 3-Division Polynomial psi_3 Doubling-Difference Identity
Over any commutative ring `R`, if `y^2 = x^3 + a*x + b`, then
`((3*x^2 + a)^2 - 8*x*y^2) - 4*x*y^2 = -(3*x^4 + 6*a*x^2 + 12*b*x - a^2)`.
-/

theorem psi3_doubling_diff_identity {R : Type*} [CommRing R] (a b x y : R)
    (hcur : y ^ 2 = x ^ 3 + a * x + b) :
    ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) - 4 * x * y ^ 2 =
    -(3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by
  calc ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) - 4 * x * y ^ 2
      = (3 * x ^ 2 + a) ^ 2 - 12 * x * y ^ 2 := by ring
    _ = (3 * x ^ 2 + a) ^ 2 - 12 * x * (x ^ 3 + a * x + b) := by rw [hcur]
    _ = -(3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by ring
