import Mathlib.Tactic.Ring

namespace R183_j0_1

/-- Exact polynomial verification of the degree-3 Velu isogeny from E: y^2 = x^3 + b
    to E': y'^2 = x'^3 - 27*b given by x' = (x^3 + 4*b)/x^2, y' = y*(x^3 - 8*b)/x^3
    (cleared of denominator x^6). -/
theorem velu_3isogeny_j0_identity (b x y : ℤ) :
    (y * (x ^ 3 - 8 * b)) ^ 2 - (x ^ 3 + 4 * b) ^ 3 + 27 * b * x ^ 6 =
      (x ^ 3 - 8 * b) ^ 2 * (y ^ 2 - x ^ 3 - b) := by
  ring

end R183_j0_1
