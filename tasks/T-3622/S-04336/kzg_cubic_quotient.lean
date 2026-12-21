import Mathlib.Tactic.Ring

/-- The cubic difference of two integers factors through `x - z`. -/
theorem kzg_cubic_quotient (x z : ℤ) :
    x ^ 3 - z ^ 3 = (x - z) * (x ^ 2 + x * z + z ^ 2) := by
  ring
