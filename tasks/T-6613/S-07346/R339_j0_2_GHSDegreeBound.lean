import Mathlib.Tactic

namespace ECDLP.R339J0

/-- GHS Weil-descent genus exponential growth bound: for `n >= 1`, `2^(n - 1) + 1 <= 2^n`. -/
theorem j0_ghs_genus_exp_bound (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) + 1 ≤ 2 ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

end ECDLP.R339J0
