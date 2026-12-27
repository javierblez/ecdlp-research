import Mathlib

namespace ECDLP.R988

/-- Projective point on the j = 0 curve `E_b : Y^2 Z = X^3 + b Z^3`. -/
def OnProjJ0 {K : Type*} [Field K] (b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3

/-- Renes-Costello-Batina (2016) complete projective addition, Algorithm 1
specialised to `a = 0`, `b3 = 3 * b`.  With
`t3 = X1*Y2 + Y1*X2`, `t4 = X1*Z2 + Z1*X2`, `t5 = Y1*Z2 + Z1*Y2`,
`A = Y1*Y2 - 3*b*(Z1*Z2)`, `B = Y1*Y2 + 3*b*(Z1*Z2)`,
`C = 3*(X1*X2)`, `D = 3*b*t4`, the RCB output is
`X3 = t3*A - t5*D`, `Y3 = A*B + C*D`, `Z3 = t5*B + t3*C`. -/
def rcb0AddX {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (X1 * Y2 + Y1 * X2) * (Y1 * Y2 - 3 * b * (Z1 * Z2))
    - (Y1 * Z2 + Z1 * Y2) * (3 * b * (X1 * Z2 + Z1 * X2))

/-- The `Y`-coordinate of the RCB-2016 `a = 0` addition (see `rcb0AddX`). -/
def rcb0AddY {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Y2 - 3 * b * (Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (3 * (X1 * X2)) * (3 * b * (X1 * Z2 + Z1 * X2))

/-- The `Z`-coordinate of the RCB-2016 `a = 0` addition (see `rcb0AddX`). -/
def rcb0AddZ {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Z2 + Z1 * Y2) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (X1 * Y2 + Y1 * X2) * (3 * (X1 * X2))

/-- H1: complete projective curve soundness of the `a = 0` RCB-2016
addition on `E_b : Y^2 Z = X^3 + b Z^3`, unconditionally for all
projective inputs (distinct points, doubling, inverses, `Z = 0`)
over an arbitrary field.  The proof is the explicit polynomial
identity `Y3^2*Z3 - X3^3 - b*Z3^3 = c1 * h1 + c2 * h2` in the two
curve equations, checked by `linear_combination`. -/
theorem H1 {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K)
    (h1 : OnProjJ0 b X1 Y1 Z1) (h2 : OnProjJ0 b X2 Y2 Z2) :
    OnProjJ0 b (rcb0AddX b X1 Y1 Z1 X2 Y2 Z2)
      (rcb0AddY b X1 Y1 Z1 X2 Y2 Z2)
      (rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold OnProjJ0 at h1 h2
  unfold OnProjJ0 rcb0AddX rcb0AddY rcb0AddZ
  linear_combination (9*X1^3*X2^3*Y2^3*b - 108*X1^3*X2^3*Y2*Z2^2*b^2 + 18*X1^3*Y2^5*Z2*b - 153*X1^3*Y2^3*Z2^3*b^2 + 135*X1^3*Y2*Z2^5*b^3 + 27*X1^2*X2^4*Y1*Y2^2*b - 81*X1^2*X2^4*Y1*Z2^2*b^2 + 54*X1^2*X2*Y1*Y2^4*Z2*b - 216*X1^2*X2*Y1*Y2^2*Z2^3*b^2 + 162*X1^2*X2*Y1*Z2^5*b^3 - 486*X1^2*X2*Y2^3*Z1*Z2^2*b^2 + 486*X1^2*X2*Y2*Z1*Z2^4*b^3 + 162*X1*X2^5*Y2*Z1^2*b^2 + 54*X1*X2^2*Y1^2*Y2^3*Z2*b - 162*X1*X2^2*Y1^2*Y2*Z2^3*b^2 + 27*X1*X2^2*Y1*Y2^4*Z1*b - 486*X1*X2^2*Y1*Y2^2*Z1*Z2^2*b^2 + 243*X1*X2^2*Y1*Z1*Z2^4*b^3 - 324*X1*X2^2*Y2^3*Z1^2*Z2*b^2 + 648*X1*X2^2*Y2*Z1^2*Z2^3*b^3 + 18*X2^3*Y1^3*Y2^2*Z2*b + 9*X2^3*Y1^2*Y2^3*Z1*b - 108*X2^3*Y1^2*Y2*Z1*Z2^2*b^2 - 81*X2^3*Y1*Y2^2*Z1^2*Z2*b^2 + 216*X2^3*Y1*Z1^2*Z2^3*b^3 + 27*X2^3*Y2^3*Z1^3*b^2 + 243*X2^3*Y2*Z1^3*Z2^2*b^3 + Y1^3*Y2^6 - 9*Y1^3*Y2^2*Z2^4*b^2 - 45*Y1^2*Y2^3*Z1*Z2^3*b^2 - 27*Y1^2*Y2*Z1*Z2^5*b^3 - 54*Y1*Y2^4*Z1^2*Z2^2*b^2 - 135*Y1*Y2^2*Z1^2*Z2^4*b^3 - 27*Y1*Z1^2*Z2^6*b^4 - 54*Y2^5*Z1^3*Z2*b^2 - 162*Y2^3*Z1^3*Z2^3*b^3) * h1 + (18*X1^6*Y2^3*b - 135*X1^6*Y2*Z2^2*b^2 + 54*X1^5*X2*Y1*Y2^2*b - 162*X1^5*X2*Y1*Z2^2*b^2 - 486*X1^5*X2*Y2*Z1*Z2*b^2 + 81*X1^4*X2^2*Y1^2*Y2*b - 486*X1^4*X2^2*Y1*Z1*Z2*b^2 - 405*X1^4*X2^2*Y2*Z1^2*b^2 + 27*X1^3*X2^3*Y1^3*b - 243*X1^3*X2^3*Y1*Z1^2*b^2 + 9*X1^3*Y1^3*Y2^2*Z2*b - 27*X1^3*Y1^3*Z2^3*b^2 - 162*X1^3*Y1*Y2^2*Z1^2*Z2*b^2 + 27*X1^3*Y1*Z1^2*Z2^3*b^3 - 36*X1^3*Y2^3*Z1^3*b^2 - 135*X1^3*Y2*Z1^3*Z2^2*b^3 + 27*X1^2*X2*Y1^4*Y2*Z2*b - 108*X1^2*X2*Y1*Y2^2*Z1^3*b^2 + 324*X1^2*X2*Y1*Z1^3*Z2^2*b^3 - 243*X1^2*X2*Y2*Z1^4*Z2*b^3 + 162*X1*X2^2*Y1^2*Y2*Z1^3*b^2 - 162*X1*X2^2*Y2*Z1^5*b^3 + Y1^6*Y2^3 + 9*Y1^3*Y2^2*Z1^3*Z2*b^2 + 45*Y1^2*Y2^3*Z1^4*b^2 + 27*Y1^2*Y2*Z1^4*Z2^2*b^3 - 81*Y1*Y2^2*Z1^5*Z2*b^3 - 216*Y1*Z1^5*Z2^3*b^4 - 54*Y2^3*Z1^6*b^3 - 243*Y2*Z1^6*Z2^2*b^4) * h2

end ECDLP.R988
