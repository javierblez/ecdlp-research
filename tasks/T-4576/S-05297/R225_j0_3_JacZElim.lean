import Mathlib.Tactic

namespace J0JacobianZElim

theorem j0_jacobian_z_elim {R : Type*} [CommRing R] (X Y : R) :
    let M := 3 * X ^ 2
    let S := 4 * X * Y ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * Y ^ 4
    Y3 ^ 2 = X3 ^ 3 + 64 * Y ^ 6 * (Y ^ 2 - X ^ 3) := by
  dsimp only
  ring

end J0JacobianZElim
