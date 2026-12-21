import Mathlib

theorem ggm_birthday_query_lower_bound (q n : ℕ)
    (hcollision : 2 * n ≤ q * (q - 1)) :
    2 * n ≤ q * q := by
  exact le_trans hcollision (Nat.mul_le_mul_left q (Nat.sub_le q 1))
