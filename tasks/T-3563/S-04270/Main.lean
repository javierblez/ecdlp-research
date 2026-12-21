import Mathlib

theorem j0_discriminant_nonzero (b : ℤ) (hb : b ≠ 0) :
    (-432 : ℤ) * b ^ 2 ≠ 0 := by
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
