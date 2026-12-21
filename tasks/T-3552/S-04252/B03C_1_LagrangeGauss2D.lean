import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B03C_1

def normSq (x y : ℤ) : ℤ := x ^ 2 + y ^ 2
def dot2 (u1 u2 v1 v2 : ℤ) : ℤ := u1 * v1 + u2 * v2
def det2 (u1 u2 v1 v2 : ℤ) : ℤ := u1 * v2 - u2 * v1

/-- Brahmagupta-Lagrange identity: `‖u‖^2 * ‖v‖^2 = ⟨u, v⟩^2 + det(u, v)^2`. -/
theorem lagrange_identity_2d (u1 u2 v1 v2 : ℤ) :
    normSq u1 u2 * normSq v1 v2 = dot2 u1 u2 v1 v2 ^ 2 + det2 u1 u2 v1 v2 ^ 2 := by
  unfold normSq dot2 det2
  ring

/-- Unimodular shear invariance: replacing `v` by `v - q*u` preserves the lattice determinant. -/
theorem unimodular_shear_det (u1 u2 v1 v2 q : ℤ) :
    det2 u1 u2 (v1 - q * u1) (v2 - q * u2) = det2 u1 u2 v1 v2 := by
  unfold det2
  ring

/-- Sharp 2D Lagrange-Gauss Hermite-Minkowski bound (`γ_2 = 2/√3`):
    if `‖u‖^2 ≤ ‖v‖^2` and `|2 * ⟨u, v⟩| ≤ ‖u‖^2`, then `3 * (‖u‖^2)^2 ≤ 4 * det(u, v)^2`. -/
theorem lagrange_gauss_hermite_bound (u1 u2 v1 v2 : ℤ)
    (hlen : normSq u1 u2 ≤ normSq v1 v2)
    (hred1 : -normSq u1 u2 ≤ 2 * dot2 u1 u2 v1 v2)
    (hred2 : 2 * dot2 u1 u2 v1 v2 ≤ normSq u1 u2) :
    3 * (normSq u1 u2) ^ 2 ≤ 4 * (det2 u1 u2 v1 v2) ^ 2 := by
  have hlag := lagrange_identity_2d u1 u2 v1 v2
  have hu_nn : 0 ≤ normSq u1 u2 := by unfold normSq; nlinarith [sq_nonneg u1, sq_nonneg u2]
  have hdot_sq : 4 * (dot2 u1 u2 v1 v2) ^ 2 ≤ (normSq u1 u2) ^ 2 := by nlinarith
  have hprod : (normSq u1 u2) ^ 2 ≤ normSq u1 u2 * normSq v1 v2 := by nlinarith
  linarith

end B03C_1
