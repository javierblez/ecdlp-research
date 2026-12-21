import Mathlib

namespace R96_2_MixedAddCost

/-- Exact field-op dominance of mixed Jacobian-affine addition (`7M + 4S`) over full Jacobian
addition (`11M + 5S`): saves `4M + 1S` per addition. -/
theorem mixed_add_cheaper_than_full (M S : ℚ) (hM : 0 < M) (hS : 0 < S) :
    7 * M + 4 * S < 11 * M + 5 * S := by
  linarith

/-- Exact `k`-addition savings identity: across `k` mixed additions, `4*k*M + k*S` ops are saved. -/
theorem mixed_add_k_savings (k : ℕ) (M S : ℚ) :
    (k : ℚ) * (11 * M + 5 * S) - (k : ℚ) * (7 * M + 4 * S) = (k : ℚ) * (4 * M + S) := by
  ring

end R96_2_MixedAddCost
