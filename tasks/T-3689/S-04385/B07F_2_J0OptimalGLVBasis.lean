import Mathlib.Tactic.Ring

namespace B07F_2

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Closed-form optimal 2D GLV short basis from Eisenstein factorization `r = c^2 - c*d + d^2`:
    `v1 = (c, d)` and `v2 = (-d, c - d)` (corresponding to `ω * (c + d*ω)`) have exact
    lattice determinant `r` and equal minimal Eisenstein norms `N(v1) = N(v2) = r`. -/
theorem j0_optimal_glv_basis_det_norms (c d : ℤ) :
    let r := eisNorm c d
    c * (c - d) - d * (-d) = r ∧
    eisNorm c d = r ∧
    eisNorm (-d) (c - d) = r := by
  unfold eisNorm
  dsimp only
  refine ⟨by ring, rfl, by ring⟩

/-- Automatic GLV kernel-lattice closure under `ω`-rotation: if `r ∣ (λ^2 + λ + 1)` and
    `v1 = (c, d)` lies in the GLV kernel (`r ∣ c + d*λ`), then `v2 = (-d, c - d)` AUTOMATICALLY
    lies in the GLV kernel (`r ∣ -d + (c - d)*λ`), since `-d + (c - d)*λ = λ*(c + d*λ) - d*(λ^2 + λ + 1)`. -/
theorem j0_optimal_glv_basis_in_kernel (r lam c d : ℤ)
    (heig : r ∣ lam ^ 2 + lam + 1)
    (hv1 : r ∣ c + d * lam) :
    r ∣ -d + (c - d) * lam := by
  rcases heig with ⟨q1, hq1⟩
  rcases hv1 with ⟨q2, hq2⟩
  refine ⟨lam * q2 - d * q1, ?_⟩
  calc
    -d + (c - d) * lam = lam * (c + d * lam) - d * (lam ^ 2 + lam + 1) := by ring
    _ = lam * (r * q2) - d * (r * q1) := by rw [hq2, hq1]
    _ = r * (lam * q2 - d * q1) := by ring

end B07F_2
