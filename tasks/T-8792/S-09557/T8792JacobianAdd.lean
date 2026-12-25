import Mathlib.Tactic

/-!
# T-8792 (`ECDLP.R381.H3`): add-2007-bl general Jacobian addition preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R381`.
-/

namespace ECDLP.R381

/-- Jacobian projective curve equation `Y^2 = X^3 + a X Z^4 + b Z^6`. -/
def jacEq {R : Type*} [CommRing R] (a b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6

/-- `U1 = X1*Z2^2`. -/
def addU1 {R : Type*} [CommRing R] (X1 Z2 : R) : R := X1 * Z2 ^ 2

/-- `U2 = X2*Z1^2`. -/
def addU2 {R : Type*} [CommRing R] (X2 Z1 : R) : R := X2 * Z1 ^ 2

/-- `S1 = Y1*Z2^3`. -/
def addS1 {R : Type*} [CommRing R] (Y1 Z2 : R) : R := Y1 * Z2 ^ 3

/-- `S2 = Y2*Z1^3`. -/
def addS2 {R : Type*} [CommRing R] (Y2 Z1 : R) : R := Y2 * Z1 ^ 3

/-- `H = U2 - U1`. -/
def addH {R : Type*} [CommRing R] (X1 Z1 X2 Z2 : R) : R :=
  addU2 X2 Z1 - addU1 X1 Z2

/-- `I = (2H)^2`. -/
def addI {R : Type*} [CommRing R] (X1 Z1 X2 Z2 : R) : R :=
  (2 * addH X1 Z1 X2 Z2) ^ 2

/-- `J = H*I`. -/
def addJ {R : Type*} [CommRing R] (X1 Z1 X2 Z2 : R) : R :=
  addH X1 Z1 X2 Z2 * addI X1 Z1 X2 Z2

/-- `r = 2*(S2 - S1)`. -/
def addR {R : Type*} [CommRing R] (Y1 Z1 Y2 Z2 : R) : R :=
  2 * (addS2 Y2 Z1 - addS1 Y1 Z2)

/-- `V = U1*I`. -/
def addV {R : Type*} [CommRing R] (X1 Z1 X2 Z2 : R) : R :=
  addU1 X1 Z2 * addI X1 Z1 X2 Z2

/-- `add-2007-bl` x-coordinate `X3 = r^2 - J - 2V`. -/
def addX3 {R : Type*} [CommRing R]
    (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (addR Y1 Z1 Y2 Z2) ^ 2 - addJ X1 Z1 X2 Z2 -
    2 * addV X1 Z1 X2 Z2

/-- `add-2007-bl` y-coordinate `Y3 = r*(V-X3) - 2*S1*J`. -/
def addY3 {R : Type*} [CommRing R]
    (X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  addR Y1 Z1 Y2 Z2 *
      (addV X1 Z1 X2 Z2 - addX3 X1 Y1 Z1 X2 Y2 Z2) -
    2 * addS1 Y1 Z2 * addJ X1 Z1 X2 Z2

/-- `add-2007-bl` z-coordinate
`Z3 = ((Z1+Z2)^2 - Z1^2 - Z2^2)*H`. -/
def addZ3 {R : Type*} [CommRing R]
    (X1 Z1 X2 Z2 : R) : R :=
  ((Z1 + Z2) ^ 2 - Z1 ^ 2 - Z2 ^ 2) * addH X1 Z1 X2 Z2

/-- `add-2007-bl` general Jacobian addition preserves the Jacobian curve
equation over any commutative ring. -/
theorem add2007_preserves {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : jacEq a b X1 Y1 Z1)
    (h2 : jacEq a b X2 Y2 Z2) :
    jacEq a b
      (addX3 X1 Y1 Z1 X2 Y2 Z2)
      (addY3 X1 Y1 Z1 X2 Y2 Z2)
      (addZ3 X1 Z1 X2 Z2) := by
  unfold jacEq at *
  simp only [addX3, addY3, addZ3, addR, addV, addJ, addI, addH,
    addS1, addS2, addU1, addU2]
  linear_combination
    ((-64) * X1 ^ 6 * Z2 ^ 18 +
      (64) * X1 ^ 3 * Y1 ^ 2 * Z2 ^ 18 +
      (64) * X2 ^ 6 * Z1 ^ 12 * Z2 ^ 6 +
      (-576) * X1 ^ 3 * X2 ^ 3 * Z1 ^ 6 * Z2 ^ 12 +
      (-384) * X1 * X2 ^ 5 * Z1 ^ 10 * Z2 ^ 8 +
      (-64) * a * X2 ^ 4 * Z1 ^ 12 * Z2 ^ 10 +
      (-64) * b * X2 ^ 3 * Z1 ^ 12 * Z2 ^ 12 +
      (-64) * X2 ^ 3 * Y1 ^ 2 * Z1 ^ 6 * Z2 ^ 12 +
      (64) * b * X1 ^ 3 * Z1 ^ 6 * Z2 ^ 18 +
      (192) * X2 * X1 ^ 5 * Z1 ^ 2 * Z2 ^ 16 +
      (768) * X1 ^ 2 * X2 ^ 4 * Z1 ^ 8 * Z2 ^ 10 +
      (-192) * X2 * b * X1 ^ 2 * Z1 ^ 8 * Z2 ^ 16 +
      (-192) * X2 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2 * Z2 ^ 16 +
      (-192) * a * X1 ^ 2 * X2 ^ 2 * Z1 ^ 8 * Z2 ^ 14 +
      (-128) * Y1 * Y2 * X1 ^ 3 * Z1 ^ 3 * Z2 ^ 15 +
      (64) * X2 * a * X1 ^ 3 * Z1 ^ 6 * Z2 ^ 16 +
      (128) * Y1 * Y2 * X2 ^ 3 * Z1 ^ 9 * Z2 ^ 9 +
      (192) * X1 * a * X2 ^ 3 * Z1 ^ 10 * Z2 ^ 12 +
      (192) * X1 * b * X2 ^ 2 * Z1 ^ 10 * Z2 ^ 14 +
      (192) * X1 * X2 ^ 2 * Y1 ^ 2 * Z1 ^ 4 * Z2 ^ 14 +
      (-384) * X1 * Y1 * Y2 * X2 ^ 2 * Z1 ^ 7 * Z2 ^ 11 +
      (384) * X2 * Y1 * Y2 * X1 ^ 2 * Z1 ^ 5 * Z2 ^ 13) * h1 +
    ((-64) * X2 ^ 6 * Z1 ^ 18 +
      (64) * X1 ^ 6 * Z1 ^ 6 * Z2 ^ 12 +
      (64) * X2 ^ 3 * Y2 ^ 2 * Z1 ^ 18 +
      (-576) * X1 ^ 3 * X2 ^ 3 * Z1 ^ 12 * Z2 ^ 6 +
      (-384) * X2 * X1 ^ 5 * Z1 ^ 8 * Z2 ^ 10 +
      (-64) * a * X1 ^ 4 * Z1 ^ 10 * Z2 ^ 12 +
      (-64) * b * X1 ^ 3 * Z1 ^ 12 * Z2 ^ 12 +
      (-64) * X1 ^ 3 * Y2 ^ 2 * Z1 ^ 12 * Z2 ^ 6 +
      (64) * b * X2 ^ 3 * Z1 ^ 18 * Z2 ^ 6 +
      (192) * X1 * X2 ^ 5 * Z1 ^ 16 * Z2 ^ 2 +
      (768) * X1 ^ 4 * X2 ^ 2 * Z1 ^ 10 * Z2 ^ 8 +
      (-192) * X1 * b * X2 ^ 2 * Z1 ^ 16 * Z2 ^ 8 +
      (-192) * X1 * X2 ^ 2 * Y2 ^ 2 * Z1 ^ 16 * Z2 ^ 2 +
      (-192) * a * X1 ^ 2 * X2 ^ 2 * Z1 ^ 14 * Z2 ^ 8 +
      (-128) * Y1 * Y2 * X2 ^ 3 * Z1 ^ 15 * Z2 ^ 3 +
      (64) * X1 * a * X2 ^ 3 * Z1 ^ 16 * Z2 ^ 6 +
      (128) * Y1 * Y2 * X1 ^ 3 * Z1 ^ 9 * Z2 ^ 9 +
      (192) * X2 * a * X1 ^ 3 * Z1 ^ 12 * Z2 ^ 10 +
      (192) * X2 * b * X1 ^ 2 * Z1 ^ 14 * Z2 ^ 10 +
      (192) * X2 * X1 ^ 2 * Y2 ^ 2 * Z1 ^ 14 * Z2 ^ 4 +
      (-384) * X2 * Y1 * Y2 * X1 ^ 2 * Z1 ^ 11 * Z2 ^ 7 +
      (384) * X1 * Y1 * Y2 * X2 ^ 2 * Z1 ^ 13 * Z2 ^ 5) * h2

/-- **T-8792 target theorem `ECDLP.R381.H3`**. -/
theorem H3 {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : jacEq a b X1 Y1 Z1) (h2 : jacEq a b X2 Y2 Z2) :
    jacEq a b
      (addX3 X1 Y1 Z1 X2 Y2 Z2)
      (addY3 X1 Y1 Z1 X2 Y2 Z2)
      (addZ3 X1 Z1 X2 Z2) :=
  add2007_preserves a b X1 Y1 Z1 X2 Y2 Z2 h1 h2

end ECDLP.R381
