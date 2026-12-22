import Mathlib.Tactic

namespace ECDLP.R339J0

/-- Extension-field multiplicative-group inclusion `(a - 1) | (a^k - 1)` for all `a : Z` and `k : N`. -/
theorem j0_tower_field_dvd (a : ℤ) (k : ℕ) : (a - 1) ∣ (a ^ k - 1) := by
  simpa [one_pow] using sub_dvd_pow_sub_pow a 1 k

end ECDLP.R339J0
