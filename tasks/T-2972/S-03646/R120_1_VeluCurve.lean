import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R120.1: Velu 3-Isogeny Target Curve Equation on j = 0 Curves
Over any commutative ring `R`, if `(x, y)` lies on `E : y^2 = x^3 + b`, then the cleared-denominator
Velu 3-isogeny image `(X, Y) = ((x^3 + 4*b)/x^2, y*(x^3 - 8*b)/x^3)` satisfies
`E' : Y^2 = X^3 - 27*b`, i.e. `(y * (x^3 - 8*b))^2 = (x^3 + 4*b)^3 - 27*b*x^6`.
-/

theorem velu_3isogeny_curve_eq
    {R : Type*} [CommRing R] (b x y : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  calc (y * (x ^ 3 - 8 * b)) ^ 2
      = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by ring
    _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by rw [hE]
    _ = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by ring
