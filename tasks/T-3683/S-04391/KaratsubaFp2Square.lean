import Mathlib

theorem karatsuba_fp2_sq_real (a b : ℤ) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring
