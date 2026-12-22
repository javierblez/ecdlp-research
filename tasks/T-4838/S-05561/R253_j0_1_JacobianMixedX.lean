import Mathlib.Tactic

namespace ECDLP.R253J0

/-- Jacobian-Affine mixed addition X-coordinate affine equivalence:
    for `X1 = x1 * Z1^2`, `Y1 = y1 * Z1^3`, `H = x2 * Z1^2 - X1`, `R = y2 * Z1^3 - Y1`,
    `X3 = R^2 - H^3 - 2 * X1 * H^2` and `Z3 = Z1 * H` satisfy
    `X3 = Z1^6 * ((y2 - y1)^2 - (x2 - x1)^2 * (x1 + x2))` and `Z3^2 = Z1^6 * (x2 - x1)^2`. -/
theorem jacobian_mixed_add_x {R : Type*} [CommRing R]
    (x1 y1 x2 y2 X1 Y1 Z1 : R)
    (hX1 : X1 = x1 * Z1 ^ 2)
    (hY1 : Y1 = y1 * Z1 ^ 3) :
    let H := x2 * Z1 ^ 2 - X1
    let Rc := y2 * Z1 ^ 3 - Y1
    let X3 := Rc ^ 2 - H ^ 3 - 2 * X1 * H ^ 2
    let Z3 := Z1 * H
    (X3 = Z1 ^ 6 * ((y2 - y1) ^ 2 - (x2 - x1) ^ 2 * (x1 + x2))) ∧
    (Z3 ^ 2 = Z1 ^ 6 * (x2 - x1) ^ 2) := by
  dsimp only
  rw [hX1, hY1]
  refine ⟨?_, ?_⟩ <;> ring

end ECDLP.R253J0
