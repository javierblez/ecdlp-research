import Mathlib

namespace T0001_R120_2

/-- BSGS space-time AM-GM lower bound:
for any table size `S` and giant-step count `T` covering `r ≤ S * T`,
`4 * r ≤ (S + T) ^ 2` (equivalent to `S + T ≥ 2 * √r`, attained at `S = T = √r`). -/
theorem bsgs_spacetime_am_gm (r S T : ℕ) (h : r ≤ S * T) :
    4 * r ≤ (S + T) ^ 2 := by
  have hsq : 4 * (S * T) ≤ (S + T) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((S : ℤ) - T)]
  omega

/-- Memory-bounded BSGS degradation: if memory is capped at `S` (`0 < S`),
then worst-case giant steps satisfy `T ≥ r / S` (i.e. `S * T ≥ r`). -/
theorem bsgs_memory_bound (r S T : ℕ) (hS : 0 < S) (h : r ≤ S * T) :
    r / S ≤ T := by
  exact Nat.div_le_of_le_mul h

end T0001_R120_2
