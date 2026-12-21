import Mathlib

theorem karatsuba_fp2_cross (a b c d : ℤ) :
    (a + b) * (c + d) - a * c - b * d = a * d + b * c := by
  ring
