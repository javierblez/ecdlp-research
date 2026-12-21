import Mathlib.Tactic.Ring

/-- The scaling `(x, y) ↦ (9x, 27y)` carries `y^2 = x^3 + b` to `y^2 = x^3 + 729 b`. -/
theorem velu_3isogeny_dual_isom (b x y : ℤ) :
    (27 * y) ^ 2 - (9 * x) ^ 3 - 729 * b = 729 * (y ^ 2 - x ^ 3 - b) := by
  ring
