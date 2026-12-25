import Mathlib.Tactic

/-!
# T-8903 (`ECDLP.R416J0.H2`): a = 0 mixed Jacobian-affine addition madd-2007-bl

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R416J0`.

Over any commutative ring `R`, for Jacobian point `(X1,Y1,Z1)` on the
a = 0 curve `Y^2 = X^3 + b Z^6` and affine point `(x2,y2)` on
`y2^2 = x2^3 + b`, proves the Bernstein-Lange mixed addition formulas

```
H  = x2*Z1^2 - X1
Z3 = 2*Z1*H  = (Z1 + H)^2 - Z1^2 - H^2
I  = 4*H^2,  J = H*I,  r = 2*(y2*Z1^3 - Y1),  V = X1*I
X3 = r^2 - J - 2*V
Y3 = r*(V - X3) - 2*Y1*J
```

preserve `Y3^2 = X3^3 + b*Z3^6`, and packages the result as
`ECDLP.R416J0.H2`.
-/

namespace ECDLP.R416J0

/-- Mixed-addition difference `H = x2 Z1^2 - X1`. -/
def maddH {R : Type*} [CommRing R] (x2 Z1 X1 : R) : R :=
  x2 * Z1 ^ 2 - X1

/-- Mixed-addition `Z3 = 2 Z1 H`. -/
def maddZ3 {R : Type*} [CommRing R] (x2 Z1 X1 : R) : R :=
  2 * Z1 * maddH x2 Z1 X1

/-- Mixed-addition `X3` (madd-2007-bl). -/
def maddX3 {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R :=
  let H := maddH x2 Z1 X1
  let I := 4 * H ^ 2
  let J := H * I
  let r := 2 * (y2 * Z1 ^ 3 - Y1)
  let V := X1 * I
  r ^ 2 - J - 2 * V

/-- Mixed-addition `Y3` (madd-2007-bl). -/
def maddY3 {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R :=
  let H := maddH x2 Z1 X1
  let I := 4 * H ^ 2
  let J := H * I
  let r := 2 * (y2 * Z1 ^ 3 - Y1)
  let V := X1 * I
  let X3 := r ^ 2 - J - 2 * V
  r * (V - X3) - 2 * Y1 * J

/-- Exact squaring identity `Z3 = (Z1 + H)^2 - Z1^2 - H^2 = 2 Z1 H`. -/
theorem madd_Z3_squaring {R : Type*} [CommRing R] (x2 Z1 X1 : R) :
    (Z1 + maddH x2 Z1 X1) ^ 2 - Z1 ^ 2 - (maddH x2 Z1 X1) ^ 2 =
      maddZ3 x2 Z1 X1 := by
  unfold maddZ3
  ring

/-- Curve preservation of madd-2007-bl for a = 0:
if `(X1,Y1,Z1)` lies on `Y^2 = X^3 + b Z^6` and `(x2,y2)` lies on
`y^2 = x^3 + b`, then the mixed-addition output lies on the same curve. -/
theorem madd_curve_pres {R : Type*} [CommRing R] (b X1 Y1 Z1 x2 y2 : R)
    (hP : Y1 ^ 2 = X1 ^ 3 + b * Z1 ^ 6)
    (hQ : y2 ^ 2 = x2 ^ 3 + b) :
    (maddY3 X1 Y1 Z1 x2 y2) ^ 2 =
      (maddX3 X1 Y1 Z1 x2 y2) ^ 3 + b * (maddZ3 x2 Z1 X1) ^ 6 := by
  unfold maddY3 maddX3 maddZ3 maddH
  linear_combination
    (64 * (x2 * Z1 ^ 2 - X1) ^ 3 *
        (X1 ^ 3 - 3 * X1 * (Z1 ^ 2) ^ 2 * x2 ^ 2 - Y1 ^ 2 +
          2 * Y1 * (Z1 ^ 2) * Z1 * y2 - (Z1 ^ 2) ^ 3 * b +
          (Z1 ^ 2) ^ 3 * x2 ^ 3)) * hP
    + (-64 * (Z1 ^ 2) ^ 3 * (x2 * Z1 ^ 2 - X1) ^ 3 *
        (X1 ^ 3 - 3 * X1 ^ 2 * (Z1 ^ 2) * x2 +
          2 * Y1 * (Z1 ^ 2) * Z1 * y2 - (Z1 ^ 2) ^ 3 * b +
          (Z1 ^ 2) ^ 3 * x2 ^ 3 -
          (Z1 ^ 2) ^ 3 * y2 ^ 2)) * hQ

/-- **T-8903 target theorem `ECDLP.R416J0.H2`**: packaged `Z3` squaring
identity and `madd-2007-bl` curve preservation over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] (b X1 Y1 Z1 x2 y2 : R)
    (hP : Y1 ^ 2 = X1 ^ 3 + b * Z1 ^ 6)
    (hQ : y2 ^ 2 = x2 ^ 3 + b) :
    ((Z1 + maddH x2 Z1 X1) ^ 2 - Z1 ^ 2 - (maddH x2 Z1 X1) ^ 2 =
        maddZ3 x2 Z1 X1) ∧
      ((maddY3 X1 Y1 Z1 x2 y2) ^ 2 =
        (maddX3 X1 Y1 Z1 x2 y2) ^ 3 + b * (maddZ3 x2 Z1 X1) ^ 6) :=
  ⟨madd_Z3_squaring x2 Z1 X1, madd_curve_pres b X1 Y1 Z1 x2 y2 hP hQ⟩

end ECDLP.R416J0
