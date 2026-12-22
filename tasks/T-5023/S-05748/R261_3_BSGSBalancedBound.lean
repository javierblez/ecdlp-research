import Mathlib.Tactic

namespace ECDLP.R261

/-- BSGS space-time AM-GM lower bound:
    for any table size `m` and giant-step count `q` covering `N` keys (`N ≤ m * q`),
    total group operations `m + q` satisfy `4 * N ≤ (m + q)^2`. -/
theorem bsgs_spacetime_bound (m q N : ℤ)
    (hcov : N ≤ m * q) :
    4 * N ≤ (m + q) ^ 2 := by
  nlinarith [sq_nonneg (m - q)]

end ECDLP.R261
