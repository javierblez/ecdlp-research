import Mathlib

namespace R116_2_CheonTradeoff

/-- Cheon AM-GM lower bound on two-stage BSGS work `T1^2 + T2^2`:
whenever `T1^2 * T2^2 ≥ r - 1`, `4 * (r - 1) ≤ (T1^2 + T2^2)^2`. -/
theorem cheon_am_gm_bound (r : ℕ) (T1 T2 : ℚ)
    (hcov : (r : ℚ) - 1 ≤ T1 ^ 2 * T2 ^ 2) :
    4 * ((r : ℚ) - 1) ≤ (T1 ^ 2 + T2 ^ 2) ^ 2 := by
  have hsq : 0 ≤ (T1 ^ 2 - T2 ^ 2) ^ 2 := sq_nonneg (T1 ^ 2 - T2 ^ 2)
  nlinarith

/-- Trivial-divisor reversion: when `d = 1` (no auxiliary input `[x^d]P`),
the Cheon bound `(r - 1) / d` equals `r - 1`, reverting to standard `Omega(sqrt(r))` ECDLP. -/
theorem cheon_reverts_at_d_one (r : ℚ) :
    (r - 1) / 1 = r - 1 := div_one _

end R116_2_CheonTradeoff
