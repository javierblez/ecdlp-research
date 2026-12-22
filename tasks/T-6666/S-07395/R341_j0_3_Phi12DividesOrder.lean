import Mathlib.Tactic

namespace ECDLP.R341J0

/-- Exact cyclotomic divisibility `Phi_12(p) = p^4 - p^2 + 1 | p^12 - 1` for `k = 12` pairing curves. -/
theorem j0_phi12_dvd_p12_sub_1 (p : ℤ) : (p ^ 4 - p ^ 2 + 1) ∣ (p ^ 12 - 1) := by
  exact ⟨(p ^ 6 - 1) * (p ^ 2 + 1), by ring⟩

end ECDLP.R341J0
