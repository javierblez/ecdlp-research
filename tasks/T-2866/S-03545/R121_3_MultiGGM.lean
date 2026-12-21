import Mathlib

namespace T0001_R121_3

/-- Multi-target GGM query-pair advantage scaling:
With `N` independent targets and `q` generic queries, the cross-target pair count is `N * q`,
and when `N * q ^ 2 ≤ r` (so `q ≤ √(r / N)`), we have `N * (q * (q - 1)) ≤ r`. -/
theorem ggm_multitarget_scaling (N q r : ℕ) (h : N * q ^ 2 ≤ r) :
    N * (q * (q - 1)) ≤ r := by
  have h1 : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have h2 : N * (q * (q - 1)) ≤ N * q ^ 2 := Nat.mul_le_mul_left N h1
  omega

end T0001_R121_3
