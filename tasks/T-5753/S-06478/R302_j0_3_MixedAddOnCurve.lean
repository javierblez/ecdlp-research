import Mathlib.Tactic

namespace ECDLP.R302J0

/-- Full `j = 0` (`a = 0`) Jacobian-Affine mixed addition curve-preservation theorem `Y3^2 = X3^3 + b*Z3^6`. -/
theorem j0_mixed_add_on_curve {R : Type*} [CommRing R]
    (X1 Y1 Z1 x2 y2 b : R)
    (h1 : Y1 ^ 2 = X1 ^ 3 + b * Z1 ^ 6)
    (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    let U2 := x2 * Z1 ^ 2
    let S2 := y2 * Z1 ^ 3
    let H := U2 - X1
    let Rval := S2 - Y1
    let X3 := Rval ^ 2 - H ^ 3 - 2 * X1 * H ^ 2
    let Y3 := Rval * (X1 * H ^ 2 - X3) - Y1 * H ^ 3
    let Z3 := Z1 * H
    Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  have hS2 : (y2 * Z1 ^ 3) ^ 2 = (x2 * Z1 ^ 2) ^ 3 + b * Z1 ^ 6 := by
    linear_combination Z1 ^ 6 * h2
  have hdiff : (y2 * Z1 ^ 3) ^ 2 - Y1 ^ 2 = (x2 * Z1 ^ 2) ^ 3 - X1 ^ 3 := by
    linear_combination hS2 - h1
  linear_combination
    ((y2 * Z1 ^ 3 - Y1) ^ 2 * (x2 * Z1 ^ 2 - X1) ^ 3 -
     (x2 * Z1 ^ 2 - X1) ^ 5 * (2 * X1 + x2 * Z1 ^ 2)) * hdiff +
    (x2 * Z1 ^ 2 - X1) ^ 6 * h1

end ECDLP.R302J0
