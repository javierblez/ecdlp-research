import Mathlib

theorem batch_inv_three (a b c inv_abc : ℤ) :
    a * (b * c * inv_abc) = (a * b * c) * inv_abc ∧
      b * (a * c * inv_abc) = (a * b * c) * inv_abc ∧
      c * (a * b * inv_abc) = (a * b * c) * inv_abc := by
  constructor
  · ring
  constructor <;> ring
