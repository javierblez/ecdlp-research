import Mathlib

theorem montgomery_ladder_constant_difference (k : ℤ) :
    (2 * k + 1) - (2 * k) = 1 ∧
    (2 * k + 2) - (2 * k + 1) = 1 := by
  constructor <;> ring
