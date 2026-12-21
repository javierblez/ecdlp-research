import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R200_j0_1

/-- Exact Jacobian projective doubling curve-preservation theorem for j=0 curves
    Y^2 = X^3 + b*Z^6 over any CommRing:
    S = 4*X*Y^2, M = 3*X^2, X' = M^2 - 2*S, Y' = M*(S - X') - 8*Y^4, Z' = 2*Y*Z
    satisfies Y'^2 = X'^3 + b*Z'^6. -/
theorem jacobian_j0_dbl_on_curve {R : Type*} [CommRing R] (b X Y Z : R)
    (hcurve : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    let S := 4 * X * Y ^ 2
    let M := 3 * X ^ 2
    let X' := M ^ 2 - 2 * S
    let Y' := M * (S - X') - 8 * Y ^ 4
    let Z' := 2 * Y * Z
    Y' ^ 2 = X' ^ 3 + b * Z' ^ 6 := by
  dsimp only
  linear_combination 64 * Y ^ 6 * hcurve

end R200_j0_1
