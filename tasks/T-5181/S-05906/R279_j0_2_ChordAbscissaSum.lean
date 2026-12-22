import Mathlib.Tactic

namespace ECDLP.R279J0

/-- Exact chord difference identity on `y^2 = x^3 + b`:
    `(x2 - x1) * (x1^2 + x1*x2 + x2^2) = (y2 - y1) * (y2 + y1)`. -/
theorem j0_chord_diff_identity {R : Type*} [CommRing R]
    (x1 y1 x2 y2 b : R)
    (hc1 : y1 ^ 2 = x1 ^ 3 + b)
    (hc2 : y2 ^ 2 = x2 ^ 3 + b) :
    (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = (y2 - y1) * (y2 + y1) := by
  linear_combination hc1 - hc2

end ECDLP.R279J0
