import Mathlib

namespace T0104_R103_1

/-- Exact GLV lattice decomposition soundness:
For any two basis vectors `(v1_1, v1_2)` and `(v2_1, v2_2)` in the kernel of `(x, y) ↦ x + λy (mod r)`,
subtracting any integer combination `b1 * v1 + b2 * v2` from `(k, 0)` preserves `k1 + λ * k2 ≡ k (mod r)`. -/
theorem glv_decomp_exact (r lam k b1 b2 v1_1 v1_2 v2_1 v2_2 : ℤ)
    (hv1 : r ∣ (v1_1 + lam * v1_2))
    (hv2 : r ∣ (v2_1 + lam * v2_2)) :
    r ∣ ((k - b1 * v1_1 - b2 * v2_1) + lam * (-b1 * v1_2 - b2 * v2_2) - k) := by
  rcases hv1 with ⟨m1, hm1⟩
  rcases hv2 with ⟨m2, hm2⟩
  refine ⟨-(b1 * m1 + b2 * m2), ?_⟩
  linear_combination (-b1) * hm1 + (-b2) * hm2

/-- Determinant invariance of the 2D GLV lattice under integer unimodular unimodular-step reduction:
replacing `v2` by `v2 - q * v1` preserves `det(v1, v2) = v1_1 * v2_2 - v1_2 * v2_1`. -/
theorem glv_det_invariant (v1_1 v1_2 v2_1 v2_2 q : ℤ) :
    v1_1 * (v2_2 - q * v1_2) - v1_2 * (v2_1 - q * v1_1) =
    v1_1 * v2_2 - v1_2 * v2_1 := by
  ring

end T0104_R103_1
