import Mathlib

theorem miller_pow_two_mul (a : ℤ) (m : ℕ) :
    a ^ (2 * m) = (a ^ m) ^ 2 := by
  rw [mul_comm 2 m, pow_mul]
