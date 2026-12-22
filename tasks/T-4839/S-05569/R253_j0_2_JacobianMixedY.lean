import Mathlib.Tactic

namespace ECDLP.R253J0

/-- Jacobian-Affine mixed addition Y-coordinate affine equivalence:
    for `X1 = x1 * Z1^2`, `Y1 = y1 * Z1^3`, `Y3 = R*(X1*H^2 - X3) - Y1*H^3` and `Z3 = Z1 * H`
    match the exact affine chord-addition ordinate scaled by `Z1^9 * (x2 - x1)^3`. -/
theorem jacobian_mixed_add_y {R : Type*} [CommRing R]
    (x1 y1 x2 y2 X1 Y1 Z1 : R)
    (hX1 : X1 = x1 * Z1 ^ 2)
    (hY1 : Y1 = y1 * Z1 ^ 3) :
    let H := x2 * Z1 ^ 2 - X1
    let Rc := y2 * Z1 ^ 3 - Y1
    let X3 := Rc ^ 2 - H ^ 3 - 2 * X1 * H ^ 2
    let Y3 := Rc * (X1 * H ^ 2 - X3) - Y1 * H ^ 3
    let Z3 := Z1 * H
    (Y3 = Z1 ^ 9 * ((y2 - y1) * ((x2 - x1) ^ 2 * x1 - ((y2 - y1) ^ 2 - (x2 - x1) ^ 2 * (x1 + x2))) -
      y1 * (x2 - x1) ^ 3)) ∧
    (Z3 ^ 3 = Z1 ^ 9 * (x2 - x1) ^ 3) := by
  dsimp only
  rw [hX1, hY1]
  refine ⟨?_, ?_⟩ <;> ring

end ECDLP.R253J0
