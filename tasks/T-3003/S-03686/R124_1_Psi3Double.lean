import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R124.1: Division-Polynomial Doubling Numerator Identity on j = 0 Curves
Over any commutative ring `R`, if `y^2 = x^3 + b`, then the division-polynomial doubling numerator
`x * psi_2^2 - psi_1 * psi_3 = x * (2 * y)^2 - (3 * x^4 + 12 * b * x)` equals the tangent-doubling
numerator `9 * x^4 - 8 * x * y^2`.
-/

theorem j0_divpoly_psi3_doubling
    {R : Type*} [CommRing R] (b x y : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    x * (2 * y) ^ 2 - (3 * x ^ 4 + 12 * b * x) = 9 * x ^ 4 - 8 * x * y ^ 2 := by
  calc x * (2 * y) ^ 2 - (3 * x ^ 4 + 12 * b * x)
      = 4 * x * y ^ 2 - 3 * x ^ 4 - 12 * b * x := by ring
    _ = 4 * x * (x ^ 3 + b) - 3 * x ^ 4 - 12 * b * x := by rw [hE]
    _ = 9 * x ^ 4 - 8 * x * (x ^ 3 + b) := by ring
    _ = 9 * x ^ 4 - 8 * x * y ^ 2 := by rw [← hE]
