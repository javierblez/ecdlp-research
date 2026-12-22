import Mathlib.Tactic

namespace ECDLP.R280J0

/-- Sharp Hasse-Weil bound from the j=0 CM norm equation `4 * p = t^2 + 3 * y^2`:
    both `t^2 <= 4 * p` and `3 * y^2 <= 4 * p`. -/
theorem j0_hasse_norm_bound (p t y : ℤ)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    (t ^ 2 ≤ 4 * p) ∧ (3 * y ^ 2 ≤ 4 * p) := by
  exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg t]⟩

end ECDLP.R280J0
