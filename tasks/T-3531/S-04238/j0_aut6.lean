import Mathlib.Tactic.Ring

/-- If `w^3 = 1` and `(x, y)` lies on `y^2 = x^3 + b`, then `(w*x, -y)` does too. -/
theorem j0_aut6_preserves_curve (b w x y : ℤ) (hw : w ^ 3 = 1) (h : y ^ 2 = x ^ 3 + b) :
    (-y) ^ 2 = (w * x) ^ 3 + b := by
  have hx : (w * x) ^ 3 = x ^ 3 := by
    calc
      (w * x) ^ 3 = w ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hw]
      _ = x ^ 3 := by ring
  calc
    (-y) ^ 2 = y ^ 2 := by ring
    _ = x ^ 3 + b := h
    _ = (w * x) ^ 3 + b := by rw [hx]
