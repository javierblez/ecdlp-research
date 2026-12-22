import Mathlib.Tactic

namespace ECDLP.R302J0

/-- Equivalence of Jacobian mixed-addition `X3 = R^2 - H^3 - 2*X1*H^2` with `R^2 - H^2*(X1 + U2)`. -/
theorem j0_mixed_add_x3 {R : Type*} [CommRing R]
    (X1 U2 Rval : R) :
    let H := U2 - X1
    Rval ^ 2 - H ^ 3 - 2 * X1 * H ^ 2 = Rval ^ 2 - H ^ 2 * (X1 + U2) := by
  dsimp only
  ring

end ECDLP.R302J0
