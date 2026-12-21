import Mathlib

theorem frost_lagrange_num_sum (x1 x2 : ℤ) :
    x2 + (-x1) = x2 - x1 := by
  simp [sub_eq_add_neg]
