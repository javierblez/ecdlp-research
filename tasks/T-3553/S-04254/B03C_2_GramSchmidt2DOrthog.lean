import Mathlib.Tactic.Ring

namespace B03C_2

def normSq (x y : ℤ) : ℤ := x ^ 2 + y ^ 2
def dot2 (u1 u2 v1 v2 : ℤ) : ℤ := u1 * v1 + u2 * v2
def det2 (u1 u2 v1 v2 : ℤ) : ℤ := u1 * v2 - u2 * v1

/-- Cleared-denominator Gram-Schmidt orthogonal projection `v_orth = ‖u‖^2 * v - ⟨u, v⟩ * u`
    is strictly orthogonal to `u`. -/
theorem gs2d_orthogonality (u1 u2 v1 v2 : ℤ) :
    let N := normSq u1 u2
    let d := dot2 u1 u2 v1 v2
    dot2 u1 u2 (N * v1 - d * u1) (N * v2 - d * u2) = 0 := by
  unfold normSq dot2
  dsimp only
  ring

/-- Cleared-denominator Gram-Schmidt norm-determinant law:
    `‖v_orth‖^2 = ‖u‖^2 * det(u, v)^2` (equivalent to `‖u‖^2 * ‖v*‖^2 = det(u, v)^2`). -/
theorem gs2d_norm_det_law (u1 u2 v1 v2 : ℤ) :
    let N := normSq u1 u2
    let d := dot2 u1 u2 v1 v2
    normSq (N * v1 - d * u1) (N * v2 - d * u2) = N * det2 u1 u2 v1 v2 ^ 2 := by
  unfold normSq dot2 det2
  dsimp only
  ring

/-- Exact Pythagorean energy splitting in the cleared-denominator Gram-Schmidt basis `(u, v_orth)`:
    `‖α*u + β*v_orth‖^2 = α^2 * ‖u‖^2 + β^2 * ‖u‖^2 * det(u, v)^2`. -/
theorem gs2d_pythagoras_split (u1 u2 v1 v2 alpha beta : ℤ) :
    let N := normSq u1 u2
    let d := dot2 u1 u2 v1 v2
    let vo1 := N * v1 - d * u1
    let vo2 := N * v2 - d * u2
    normSq (alpha * u1 + beta * vo1) (alpha * u2 + beta * vo2) =
      alpha ^ 2 * N + beta ^ 2 * N * det2 u1 u2 v1 v2 ^ 2 := by
  unfold normSq dot2 det2
  dsimp only
  ring

end B03C_2
