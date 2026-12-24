import Mathlib.Tactic

/-!
# T-8299 companion: madd-2007-bl exact curve preservation on j = 0 curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R398J0`
proving `ECDLP.R398J0.H2`: for `madd-2007-bl` mixed addition on `j = 0`
Jacobian curves `E_b : Y^2 = X^3 + b*Z^6`, whenever
`Y1^2 = X1^3 + b*Z1^6` (projective point) and `y2^2 = x2^3 + b`
(affine point `Z2 = 1`), the mixed-addition output satisfies
`maddY^2 = maddX^3 + b * maddZ^6`.
-/

namespace ECDLP.R398J0

/-- `madd-2007-bl` mixed addition X-coordinate on `j = 0` Jacobian curves
`E_b : Y^2 = X^3 + b * Z^6`. -/
def maddX {R : Type*} [CommRing R] (_b X1 Y1 Z1 x2 y2 : R) : R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let HH := H ^ 2
  let I := 4 * HH
  let J := H * I
  let r := 2 * (S2 - Y1)
  let V := X1 * I
  r ^ 2 - J - 2 * V

/-- `madd-2007-bl` mixed addition Y-coordinate. -/
def maddY {R : Type*} [CommRing R] (_b X1 Y1 Z1 x2 y2 : R) : R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let HH := H ^ 2
  let I := 4 * HH
  let J := H * I
  let r := 2 * (S2 - Y1)
  let V := X1 * I
  let X3 := r ^ 2 - J - 2 * V
  r * (V - X3) - 2 * Y1 * J

/-- `madd-2007-bl` mixed addition Z-coordinate (`Z2 = 1`). -/
def maddZ {R : Type*} [CommRing R] (_b X1 _Y1 Z1 x2 _y2 : R) : R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let H := U2 - X1
  (Z1 + H) ^ 2 - Z1Z1 - H ^ 2

theorem H2 {R : Type*} [CommRing R] (b X1 Y1 Z1 x2 y2 : R)
    (h1 : Y1 ^ 2 = X1 ^ 3 + b * Z1 ^ 6)
    (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    maddY b X1 Y1 Z1 x2 y2 ^ 2 =
      maddX b X1 Y1 Z1 x2 y2 ^ 3 + b * maddZ b X1 Y1 Z1 x2 y2 ^ 6 := by
  unfold maddX maddY maddZ
  dsimp only
  linear_combination
    (-64*X1^6 + 192*X1^5*Z1^2*x2 + 64*X1^3*Y1^2 - 128*X1^3*Y1*Z1^3*y2 + 128*X1^3*Z1^6*b - 512*X1^3*Z1^6*x2^3 - 64*X1^3*Z1^6*y2^2 - 192*X1^2*Y1^2*Z1^2*x2 + 384*X1^2*Y1*Z1^5*x2*y2 - 576*X1^2*Z1^8*b*x2 + 384*X1^2*Z1^8*x2^4 + 384*X1^2*Z1^8*x2*y2^2 + 192*X1*Y1^2*Z1^4*x2^2 - 384*X1*Y1*Z1^7*x2^2*y2 + 960*X1*Z1^10*b*x2^2 + 384*X1*Z1^10*x2^5 - 768*X1*Z1^10*x2^2*y2^2 + 64*Y1^2*Z1^6*b - 64*Y1^2*Z1^6*y2^2 + 128*Y1*Z1^9*b*y2 + 256*Y1*Z1^9*x2^3*y2 - 128*Y1*Z1^9*y2^3 - 128*Z1^12*b^2 - 768*Z1^12*b*x2^3 + 64*Z1^12*b*y2^2 - 512*Z1^12*x2^6 + 512*Z1^12*x2^3*y2^2 + 64*Z1^12*y2^4) * h1 + (-384*X1^2*Y1^2*Z1^8*x2 - 384*X1^2*Y1*Z1^11*x2*y2 + 576*X1^2*Z1^14*b*x2 + 192*X1^2*Z1^14*x2*y2^2 + 768*X1*Y1^2*Z1^10*x2^2 + 384*X1*Y1*Z1^13*x2^2*y2 - 960*X1*Z1^16*b*x2^2 + 192*X1*Z1^16*x2^5 - 192*X1*Z1^16*x2^2*y2^2 + 64*Y1^4*Z1^6 + 128*Y1^3*Z1^9*y2 - 192*Y1^2*Z1^12*b - 576*Y1^2*Z1^12*x2^3 - 64*Y1^2*Z1^12*y2^2 - 128*Y1*Z1^15*b*y2 - 128*Y1*Z1^15*x2^3*y2 + 128*Z1^18*b^2 + 640*Z1^18*b*x2^3 + 64*Z1^18*b*y2^2 - 64*Z1^18*x2^6 + 64*Z1^18*x2^3*y2^2) * h2

end ECDLP.R398J0
