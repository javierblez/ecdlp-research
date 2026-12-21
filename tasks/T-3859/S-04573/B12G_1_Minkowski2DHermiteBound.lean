import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B12G_1

/-- Exact 2D Lagrange norm-determinant identity:
    `(a1^2 + b1^2) * (a2^2 + b2^2) = (a1*a2 + b1*b2)^2 + (a1*b2 - a2*b1)^2`. -/
theorem lagrange_2d_identity (a1 b1 a2 b2 : ℤ) :
    (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) =
      (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := by
  ring

/-- Sharp 2D Minkowski / Hermite first-minimum theorem (`γ_2^2 = 4/3`):
    for EVERY Lagrange-Gauss reduced 2D basis `v1 = (a1, b1), v2 = (a2, b2)` satisfying
    `‖v1‖^2 ≤ ‖v2‖^2` and `2*|v1 · v2| ≤ ‖v1‖^2`, we have `3 * (‖v1‖^2)^2 ≤ 4 * det(v1, v2)^2`
    (tight on the hexagonal `A_2` lattice, bounding GLV and 2D HNP shortest vectors). -/
theorem minkowski_2d_hermite_bound (a1 b1 a2 b2 : ℤ)
    (hlen : a1 ^ 2 + b1 ^ 2 ≤ a2 ^ 2 + b2 ^ 2)
    (hred1 : -(a1 ^ 2 + b1 ^ 2) ≤ 2 * (a1 * a2 + b1 * b2))
    (hred2 : 2 * (a1 * a2 + b1 * b2) ≤ a1 ^ 2 + b1 ^ 2) :
    3 * (a1 ^ 2 + b1 ^ 2) ^ 2 ≤ 4 * (a1 * b2 - a2 * b1) ^ 2 := by
  set N1 : ℤ := a1 ^ 2 + b1 ^ 2
  set N2 : ℤ := a2 ^ 2 + b2 ^ 2
  set dot : ℤ := a1 * a2 + b1 * b2
  set det : ℤ := a1 * b2 - a2 * b1
  have hlag : N1 * N2 = dot ^ 2 + det ^ 2 := lagrange_2d_identity a1 b1 a2 b2
  have hN1 : 0 ≤ N1 := by dsimp only [N1]; nlinarith
  have hsq1 : N1 ^ 2 ≤ N1 * N2 := by nlinarith
  have hdot : 4 * dot ^ 2 ≤ N1 ^ 2 := by nlinarith
  linarith

end B12G_1
