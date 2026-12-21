import Mathlib.Tactic.Ring

namespace B03A_2

/-- The d-free twisted Edwards doubling formula (`Zx = a*x^2 + y^2`, `Zy = 2 - (a*x^2 + y^2)`)
    preserves `a*x^2 + y^2 = 1 + d*x^2*y^2` in cleared-denominator form over any `CommRing R`. -/
theorem twisted_edwards_double_on_curve {R : Type*} [CommRing R] (a d x y : R)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    let X' := 2 * x * y
    let Y' := y ^ 2 - a * x ^ 2
    let Zx := a * x ^ 2 + y ^ 2
    let Zy := 2 - (a * x ^ 2 + y ^ 2)
    a * X' ^ 2 * Zy ^ 2 + Y' ^ 2 * Zx ^ 2 = Zx ^ 2 * Zy ^ 2 + d * X' ^ 2 * Y' ^ 2 := by
  dsimp only
  have hu : d * x ^ 2 * y ^ 2 = a * x ^ 2 + y ^ 2 - 1 := by
    have := congrArg (· - 1) h
    simpa [add_sub_cancel_left] using this.symm
  calc
    a * (2 * x * y) ^ 2 * (2 - (a * x ^ 2 + y ^ 2)) ^ 2 +
        (y ^ 2 - a * x ^ 2) ^ 2 * (a * x ^ 2 + y ^ 2) ^ 2
        = (a * x ^ 2 + y ^ 2) ^ 2 * (2 - (a * x ^ 2 + y ^ 2)) ^ 2 +
          4 * (a * x ^ 2 + y ^ 2 - 1) * (y ^ 2 - a * x ^ 2) ^ 2 := by ring
    _ = (a * x ^ 2 + y ^ 2) ^ 2 * (2 - (a * x ^ 2 + y ^ 2)) ^ 2 +
        4 * (d * x ^ 2 * y ^ 2) * (y ^ 2 - a * x ^ 2) ^ 2 := by rw [← hu]
    _ = (a * x ^ 2 + y ^ 2) ^ 2 * (2 - (a * x ^ 2 + y ^ 2)) ^ 2 +
        d * (2 * x * y) ^ 2 * (y ^ 2 - a * x ^ 2) ^ 2 := by ring

/-- Twisted Edwards negation `(-x, y)` lies on the curve, and adding `(x, y) + (-x, y)`
    has `X3 = 0` and `Y3 = Zy = 1 + d*x^2*y^2` (exact neutral element `(0, 1)`). -/
theorem twisted_edwards_neg_and_inverse {R : Type*} [CommRing R] (a d x y : R)
    (h : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    (a * (-x) ^ 2 + y ^ 2 = 1 + d * (-x) ^ 2 * y ^ 2) ∧
    (x * y + y * (-x) = 0) ∧
    (y * y - a * x * (-x) = 1 - d * x * (-x) * y * y) := by
  refine ⟨?_, by ring, ?_⟩
  · calc
      a * (-x) ^ 2 + y ^ 2 = a * x ^ 2 + y ^ 2 := by ring
      _ = 1 + d * x ^ 2 * y ^ 2 := h
      _ = 1 + d * (-x) ^ 2 * y ^ 2 := by ring
  · calc
      y * y - a * x * (-x) = a * x ^ 2 + y ^ 2 := by ring
      _ = 1 + d * x ^ 2 * y ^ 2 := h
      _ = 1 - d * x * (-x) * y * y := by ring

end B03A_2
