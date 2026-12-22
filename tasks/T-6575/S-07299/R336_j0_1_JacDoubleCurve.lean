import Mathlib.Tactic

namespace ECDLP.R336J0

/-- Exact Jacobian-coordinate doubling curve preservation on `j = 0` (`a = 0`, `Y^2 = X^3 + b*Z^6`). -/
theorem j0_jac_double_curve {R : Type*} [CommRing R] (X Y Z b : R)
    (h : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    let M := 3 * X ^ 2
    let S := 4 * X * Y ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * Y ^ 4
    let Z3 := 2 * Y * Z
    Y3 ^ 2 = X3 ^ 3 + b * Z3 ^ 6 := by
  dsimp only
  linear_combination 64 * Y ^ 6 * h

end ECDLP.R336J0
