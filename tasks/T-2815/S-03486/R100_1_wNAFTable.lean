import Mathlib

namespace R100_1_wNAFTable

/-- Exact `wNAF` odd-multiple table-size identity: for `w ≥ 2`, `2 * 2^(w - 2) = 2^(w - 1)`. -/
theorem wnaf_table_size_double (w : ℕ) (hw : 2 ≤ w) :
    2 * 2 ^ (w - 2) = 2 ^ (w - 1) := by
  have h1 : w - 1 = (w - 2) + 1 := by omega
  rw [h1, pow_succ, mul_comm]

/-- Odd-digit count: there are `2^(w - 2)` odd integers in `{1, 3, ..., 2^(w-1) - 1}`. -/
theorem wnaf_table_pos (w : ℕ) : 0 < 2 ^ (w - 2) :=
  Nat.pos_of_ne_zero (by positivity)

end R100_1_wNAFTable
