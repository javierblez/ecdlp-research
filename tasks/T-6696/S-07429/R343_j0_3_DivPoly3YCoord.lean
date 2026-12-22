import Mathlib.Tactic

namespace ECDLP.R343J0

/-- Exact $y$-coordinate criterion for non-vertical 3-torsion points: $x^3 + 4 b = 0$ implies $y^2 = -3 b$. -/
theorem j0_divpoly3_y_coord {R : Type*} [CommRing R] (x y b : R)
    (hx : x ^ 3 + 4 * b = 0) (hE : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = -3 * b := by
  linear_combination hE + hx

end ECDLP.R343J0
