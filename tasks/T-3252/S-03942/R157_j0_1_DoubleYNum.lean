import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R157_j0.1: j=0 4-Division Polynomial y([2]P) Numerator Identity
Over any commutative ring `R`, if `y^2 = x^3 + b`, then
`3*x^2*(4*x*y^2 - x*(x^3 - 8*b)) - 8*y^4 = x^6 + 20*b*x^3 - 8*b^2`.
-/

theorem j0_psi4_double_y_num {R : Type*} [CommRing R] (b x y : R)
    (hcur : y ^ 2 = x ^ 3 + b) :
    3 * x ^ 2 * (4 * x * y ^ 2 - x * (x ^ 3 - 8 * b)) - 8 * y ^ 4 =
    x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  calc 3 * x ^ 2 * (4 * x * y ^ 2 - x * (x ^ 3 - 8 * b)) - 8 * y ^ 4
      = 3 * x ^ 2 * (4 * x * y ^ 2 - x * (x ^ 3 - 8 * b)) - 8 * (y ^ 2) ^ 2 := by ring
    _ = 3 * x ^ 2 * (4 * x * (x ^ 3 + b) - x * (x ^ 3 - 8 * b)) - 8 * (x ^ 3 + b) ^ 2 := by rw [hcur]
    _ = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by ring
