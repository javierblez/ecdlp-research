import Mathlib

def ed_eq (a d x y : ℤ) : ℤ := a * x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2

theorem edwards_neutral_on_curve (a d : ℤ) :
    ed_eq a d 0 1 = 0 := by
  unfold ed_eq
  norm_num
