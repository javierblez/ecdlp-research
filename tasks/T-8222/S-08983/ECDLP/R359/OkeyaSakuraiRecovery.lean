import Mathlib.Tactic

namespace ECDLP.R359

/--
Main theorem `ECDLP.R359.H3`: Okeya–Sakurai square-root-free $y$-coordinate recovery
identity over any `CommRing R`.
For any two points `P = (xP, yP)` and `Q = (xQ, yQ)` on `y^2 = x^3 + a * x + b`, with
`Nplus = (yQ - yP)^2 - (xP + xQ) * (xQ - xP)^2`, proves:
`2 * yP * yQ = (xP + xQ) * (xP * xQ + a) + 2 * b - Nplus`.
-/
theorem H3 {R : Type*} [CommRing R] (a b xP yP xQ yQ : R)
    (hEP : yP ^ 2 = xP ^ 3 + a * xP + b)
    (hEQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b) :
    let Nplus : R := (yQ - yP) ^ 2 - (xP + xQ) * (xQ - xP) ^ 2
    2 * yP * yQ = (xP + xQ) * (xP * xQ + a) + 2 * b - Nplus := by
  dsimp only
  linear_combination hEP + hEQ

/--
Explicit Field-level Okeya–Sakurai $y$-recovery formula:
over any `Field F` with `char(F) ≠ 2`, `yP ≠ 0`, and `xQ ≠ xP`, letting
`xPQ = ((yQ - yP) / (xQ - xP))^2 - xP - xQ` be the exact affine $x$-coordinate of `P + Q`,
proves that `yQ` is recovered without any square root or sign ambiguity as:
`yQ = ((xP + xQ) * (xP * xQ + a) + 2 * b - xPQ * (xQ - xP)^2) / (2 * yP)`.
-/
theorem okeya_sakurai_y_recovery_field {F : Type*} [Field F] (a b xP yP xQ yQ : F)
    (h2 : (2 : F) ≠ 0) (hyP : yP ≠ 0) (hx : xQ - xP ≠ 0)
    (hEP : yP ^ 2 = xP ^ 3 + a * xP + b)
    (hEQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b) :
    let xPQ : F := ((yQ - yP) / (xQ - xP)) ^ 2 - xP - xQ
    yQ = ((xP + xQ) * (xP * xQ + a) + 2 * b - xPQ * (xQ - xP) ^ 2) / (2 * yP) := by
  intro xPQ
  have hN : xPQ * (xQ - xP) ^ 2 = (yQ - yP) ^ 2 - (xP + xQ) * (xQ - xP) ^ 2 := by
    dsimp only [xPQ]
    field_simp [hx]
    ring
  have h3 : 2 * yP * yQ = (xP + xQ) * (xP * xQ + a) + 2 * b - xPQ * (xQ - xP) ^ 2 := by
    rw [hN]
    exact H3 a b xP yP xQ yQ hEP hEQ
  have h2yP : (2 : F) * yP ≠ 0 := mul_ne_zero h2 hyP
  rw [eq_div_iff h2yP, mul_comm]
  exact h3

/--
Single-inversion projective XZ Okeya–Sakurai full `(X : Y : Z)` recovery over any `CommRing R`:
from projective ladder outputs `(X1 : Z1)` for `Q = [k]P` (`X1 = xQ * Z1`) and
`(X2 : Z2)` for `P + Q = [k+1]P` (`X2 = xPQ * Z2`) where `xPQ * (xQ - xP)^2 = Nplus`,
setting:
  `X_out = 2 * yP * X1 * Z1 * Z2`
  `Y_out = Z2 * ((xP * Z1 + X1) * (xP * X1 + a * Z1) + 2 * b * Z1^2) - X2 * (X1 - xP * Z1)^2`
  `Z_out = 2 * yP * Z1^2 * Z2`
proves `X_out = Z_out * xQ` and `Y_out = Z_out * yQ`.
-/
theorem okeya_sakurai_projective_recovery {R : Type*} [CommRing R]
    (a b xP yP xQ yQ xPQ X1 Z1 X2 Z2 : R)
    (hEP : yP ^ 2 = xP ^ 3 + a * xP + b)
    (hEQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hPQ : xPQ * (xQ - xP) ^ 2 = (yQ - yP) ^ 2 - (xP + xQ) * (xQ - xP) ^ 2)
    (h1 : X1 = xQ * Z1) (h2 : X2 = xPQ * Z2) :
    let X_out : R := 2 * yP * X1 * Z1 * Z2
    let Y_out : R :=
      Z2 * ((xP * Z1 + X1) * (xP * X1 + a * Z1) + 2 * b * Z1 ^ 2) -
        X2 * (X1 - xP * Z1) ^ 2
    let Z_out : R := 2 * yP * Z1 ^ 2 * Z2
    X_out = Z_out * xQ ∧ Y_out = Z_out * yQ := by
  subst h1 h2
  have h3 : 2 * yP * yQ = (xP + xQ) * (xP * xQ + a) + 2 * b - xPQ * (xQ - xP) ^ 2 := by
    rw [hPQ]
    exact H3 a b xP yP xQ yQ hEP hEQ
  constructor
  · ring
  · linear_combination -Z1 ^ 2 * Z2 * h3

/--
Dual difference-point Okeya–Sakurai identity using `P - Q` (`Nminus`):
`2 * yP * yQ = Nminus - (xP + xQ) * (xP * xQ + a) - 2 * b`.
-/
theorem okeya_sakurai_diff_dual {R : Type*} [CommRing R] (a b xP yP xQ yQ : R)
    (hEP : yP ^ 2 = xP ^ 3 + a * xP + b)
    (hEQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b) :
    let Nminus : R := (yQ + yP) ^ 2 - (xP + xQ) * (xQ - xP) ^ 2
    2 * yP * yQ = Nminus - (xP + xQ) * (xP * xQ + a) - 2 * b := by
  dsimp only
  linear_combination -hEP - hEQ

end ECDLP.R359
