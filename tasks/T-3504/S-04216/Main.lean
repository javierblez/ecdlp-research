import Mathlib

theorem j0_velu_double_codomain (b : ℤ) :
    (-27 : ℤ) * (-27 * b) = 729 * b ∧
    (729 : ℤ) * b = 3 ^ 6 * b := by
  constructor <;> ring
