import Mathlib.Tactic

namespace ECDLP.R253J0

/-- CM `[omega]` equivariance of Jacobian-Affine mixed addition on j=0 curves:
    when `omega^3 = 1`, replacing `(X1, x2)` with `(omega * X1, omega * x2)` leaves `X3` and `Y3`
    strictly invariant while scaling `Z3` by `omega`, so `omega * Z3'^2 = Z3^2` and `Z3'^3 = Z3^3`. -/
theorem jacobian_mixed_add_cm {R : Type*} [CommRing R]
    (X1 Y1 Z1 x2 y2 omega : R)
    (hw3 : omega ^ 3 = 1) :
    let H := x2 * Z1 ^ 2 - X1
    let Rc := y2 * Z1 ^ 3 - Y1
    let X3 := Rc ^ 2 - H ^ 3 - 2 * X1 * H ^ 2
    let Y3 := Rc * (X1 * H ^ 2 - X3) - Y1 * H ^ 3
    let Z3 := Z1 * H
    let H' := (omega * x2) * Z1 ^ 2 - (omega * X1)
    let X3' := Rc ^ 2 - H' ^ 3 - 2 * (omega * X1) * H' ^ 2
    let Y3' := Rc * ((omega * X1) * H' ^ 2 - X3') - Y1 * H' ^ 3
    let Z3' := Z1 * H'
    (X3' = X3) ∧ (Y3' = Y3) ∧ (Z3' = omega * Z3) := by
  dsimp only
  set H := x2 * Z1 ^ 2 - X1
  set Rc := y2 * Z1 ^ 3 - Y1
  have hH : omega * x2 * Z1 ^ 2 - omega * X1 = omega * H := by
    simp only [H]
    ring
  rw [hH]
  have hX : Rc ^ 2 - (omega * H) ^ 3 - 2 * (omega * X1) * (omega * H) ^ 2 =
      Rc ^ 2 - H ^ 3 - 2 * X1 * H ^ 2 := by
    linear_combination -(H ^ 3 + 2 * X1 * H ^ 2) * hw3
  refine ⟨hX, ?_, by ring⟩
  rw [hX]
  linear_combination (Rc * X1 * H ^ 2 - Y1 * H ^ 3) * hw3

end ECDLP.R253J0
