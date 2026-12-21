import Mathlib

namespace R94_3_GLVCost

/-- GLV Shamir doubling-count halving: if standard scalar multiplication performs `2 * h`
doublings and GLV Shamir performs `h` simultaneous doublings, GLV saves `h` doublings. -/
theorem glv_shamir_halves_doublings (h : ℕ) :
    2 * h - h = h := by
  omega

/-- Combined GLV+NAF operation-count bound: `h` doublings plus `w` additions with `w ≤ h`
totals at most `2 * h` group operations. -/
theorem glv_naf_total_ops_bound (h w : ℕ) (hw : w ≤ h) :
    h + w ≤ 2 * h := by
  omega

end R94_3_GLVCost
