import Mathlib

namespace T0001_R121_2

/-- Shoup GGM square-root query barrier (integer form):
if `q ^ 2 ≤ r`, then `q * (q - 1) ≤ r`, and if `2 * q ^ 2 ≤ r`, then
`2 * (q * (q - 1)) ≤ r` (corresponding to Shoup's `q(q-1)/(2r) ≤ 1/4`). -/
theorem ggm_advantage_sqrt_barrier (q r : ℕ) (h : q ^ 2 ≤ r) :
    q * (q - 1) ≤ r := by
  have h1 : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  omega

/-- Quarter-advantage threshold: `4 * (q * (q - 1) / 2) ≤ r` whenever `2 * q ^ 2 ≤ r`. -/
theorem ggm_quarter_advantage_bound (q r : ℕ) (h : 2 * q ^ 2 ≤ r) :
    4 * (q * (q - 1) / 2) ≤ r := by
  have h1 : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have h2 : 2 * (q * (q - 1) / 2) ≤ q * (q - 1) := Nat.mul_div_le (q * (q - 1)) 2
  omega

end T0001_R121_2
