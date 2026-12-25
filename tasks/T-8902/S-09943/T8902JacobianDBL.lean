import Mathlib.Tactic

/-!
# T-8902 (`ECDLP.R416J0.H1`): Jacobian `dbl-2009-l` preservation on `j = 0`

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R416J0

/-- `D = 2*((X+Y^2)^2 - X^2 - Y^4)`. -/
def dblD {R : Type*} [CommRing R] (X Y : R) : R :=
  2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2)

/-- `X3 = (3 X^2)^2 - 2 D`. -/
def dblX {R : Type*} [CommRing R] (X Y : R) : R :=
  (3 * X ^ 2) ^ 2 - 2 * dblD X Y

/-- `Y3 = (3 X^2)*(D - X3) - 8*(Y^2)^2`. -/
def dblY {R : Type*} [CommRing R] (X Y : R) : R :=
  3 * X ^ 2 * (dblD X Y - dblX X Y) - 8 * (Y ^ 2) ^ 2

/-- `Z3 = 2*Y1*Z1`. -/
def dblZ {R : Type*} [CommRing R] (Y Z : R) : R := 2 * Y * Z

/-- **`ECDLP.R416J0.H1`**: over any commutative ring:
1. the squaring trick `D = 2*((X+Y^2)^2 - X^2 - Y^4) = 4*X*Y^2`;
2. Lange's `dbl-2009-l` formulas preserve the `j = 0` Jacobian equation
   `Y^2 = X^3 + b*Z^6`:
   if `Y^2 = X^3 + b*Z^6`, then
   `dblY^2 = dblX^3 + b*dblZ^6`. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ X Y : R,
      dblD X Y = 4 * X * Y ^ 2 ∧
      2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2) = 4 * X * Y ^ 2) ∧
    (∀ b X Y Z : R, Y ^ 2 = X ^ 3 + b * Z ^ 6 →
      dblY X Y ^ 2 = dblX X Y ^ 3 + b * dblZ Y Z ^ 6) := by
  constructor
  · intro X Y
    constructor
    · simp only [dblD]
      ring
    · ring
  · intro b X Y Z h
    simp only [dblY, dblX, dblD, dblZ]
    linear_combination 64 * Y ^ 6 * h

end ECDLP.R416J0
