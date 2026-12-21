import Mathlib

def disc_sw (a b : ℤ) : ℤ := -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem j0_discriminant_formula (b : ℤ) :
    disc_sw 0 b = -432 * b ^ 2 := by
  unfold disc_sw
  norm_num
  ring
