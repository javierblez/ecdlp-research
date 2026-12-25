import Mathlib.Tactic

/-!
# T-9200 (`ECDLP.R396.H2`): projective Hessian Sylvester-Smart addition

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R396

/-- Projective Hessian `X3 = Y1^2 X2 Z2 - Y2^2 X1 Z1`. -/
def hessX3 {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1

/-- Projective Hessian `Y3 = X1^2 Y2 Z2 - X2^2 Y1 Z1`. -/
def hessY3 {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1

/-- Projective Hessian `Z3 = Z1^2 X2 Y2 - Z2^2 X1 Y1`. -/
def hessZ3 {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1

/-- **`ECDLP.R396.H2`**: over any commutative ring, if `(X1,Y1,Z1)`
and `(X2,Y2,Z2)` lie on the Hessian cubic
`X^3 + Y^3 + Z^3 = 3 d X Y Z`, then the Sylvester-Smart projective sum
`(X3,Y3,Z3)` lies on the same cubic. -/
theorem H2 {R : Type*} [CommRing R]
    (d X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 = 3 * d * X1 * Y1 * Z1)
    (h2 : X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 = 3 * d * X2 * Y2 * Z2) :
    hessX3 X1 Y1 Z1 X2 Y2 Z2 ^ 3 +
        hessY3 X1 Y1 Z1 X2 Y2 Z2 ^ 3 +
        hessZ3 X1 Y1 Z1 X2 Y2 Z2 ^ 3 =
      3 * d * hessX3 X1 Y1 Z1 X2 Y2 Z2 *
        hessY3 X1 Y1 Z1 X2 Y2 Z2 *
        hessZ3 X1 Y1 Z1 X2 Y2 Z2 := by
  simp only [hessX3, hessY3, hessZ3]
  linear_combination
    (3 * d * X2 * Y1 ^ 3 * Y2 * Z2 ^ 4 +
      3 * d * X2 * Y2 ^ 4 * Z1 ^ 3 * Z2 +
      X1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 -
      3 * X1 * X2 ^ 2 * Y1 * Y2 ^ 2 * Z1 * Z2 ^ 2 -
      Y1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 -
      Y1 ^ 3 * Z2 ^ 6 -
      Y2 ^ 6 * Z1 ^ 3 -
      Y2 ^ 3 * Z1 ^ 3 * Z2 ^ 3) * h1 +
    (-3 * d * X1 * Y1 ^ 4 * Z1 * Z2 ^ 3 -
      3 * d * X1 * Y1 * Y2 ^ 3 * Z1 ^ 4 +
      3 * X1 ^ 2 * X2 * Y1 ^ 2 * Y2 * Z1 ^ 2 * Z2 -
      X2 ^ 3 * Y1 ^ 3 * Z1 ^ 3 +
      Y1 ^ 6 * Z2 ^ 3 +
      Y1 ^ 3 * Y2 ^ 3 * Z1 ^ 3 +
      Y1 ^ 3 * Z1 ^ 3 * Z2 ^ 3 +
      Y2 ^ 3 * Z1 ^ 6) * h2

end ECDLP.R396
