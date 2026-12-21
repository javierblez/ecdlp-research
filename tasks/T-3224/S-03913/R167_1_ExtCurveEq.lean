import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R167.1: Extended Twisted Edwards Projective Curve Equation & T-Invariant
Over any commutative ring `R`, if `a*x^2 + y^2 = 1 + d*x^2*y^2`, `X = x*Z`,
`Y = y*Z`, and `T = x*y*Z`, then `a*X^2 + Y^2 = Z^2 + d*T^2` and `X*Y = Z*T`.
-/

theorem extended_edwards_curve_eq {R : Type*} [CommRing R] (a d x y X Y Z T : R)
    (hcur : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hX : X = x * Z) (hY : Y = y * Z) (hT : T = x * y * Z) :
    (a * X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2) ∧ (X * Y = Z * T) := by
  rw [hX, hY, hT]
  constructor
  · calc a * (x * Z) ^ 2 + (y * Z) ^ 2
        = (a * x ^ 2 + y ^ 2) * Z ^ 2 := by ring
      _ = (1 + d * x ^ 2 * y ^ 2) * Z ^ 2 := by rw [hcur]
      _ = Z ^ 2 + d * (x * y * Z) ^ 2 := by ring
  · ring
