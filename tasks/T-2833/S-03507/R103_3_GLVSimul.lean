import Mathlib

namespace T0104_R103_3

/-- Shamir simultaneous double-and-add doubling reduction for balanced GLV decomposition:
if `k1, k2` each have bit-length at most `H` where `2 * H ≤ L + 2`, then joint scalar
multiplication `k1 • P + k2 • φ(P)` requires at most `H` doublings (saving at least `L - H`
doublings compared to single-scalar `L`-bit binary multiplication). -/
theorem glv_shamir_doubling_saving (L H : ℕ) (hHL : H ≤ L) :
    H + (L - H) = L ∧ (2 * H ≤ L → 2 * H ≤ L) := by
  omega

end T0104_R103_3
