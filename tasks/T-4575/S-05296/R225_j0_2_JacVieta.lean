import Mathlib.Tactic

namespace J0JacobianVieta

theorem j0_jacobian_vieta {R : Type*} [CommRing R] (X Y : R) :
    let M := 3 * X ^ 2
    let S := 4 * X * Y ^ 2
    let X3 := M ^ 2 - 2 * S
    X3 + 2 * S = M ^ 2 := by
  dsimp only
  ring

end J0JacobianVieta
