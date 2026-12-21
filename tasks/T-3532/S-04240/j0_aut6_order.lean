import Mathlib.Tactic.Ring

/-- If `w^3 = 1`, then `(-w)^6 = 1`. -/
theorem j0_aut6_order_six (w : ℤ) (hw : w ^ 3 = 1) : (-w) ^ 6 = 1 := by
  calc
    (-w) ^ 6 = w ^ 6 := by ring
    _ = (w ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hw]
    _ = 1 := by ring
