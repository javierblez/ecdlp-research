import Mathlib.Tactic.Ring

namespace R199_j0_1

/-- Tangent line function L_T(x, y) = 2*y1*(y - y1) - 3*x1^2*(x - x1) on a j=0 curve
    y^2 = x^3 + b vanishes at the tangency point P = (x1, y1). -/
theorem tangent_line_vanishes_at_P {R : Type*} [CommRing R] (x1 y1 : R) :
    2 * y1 * (y1 - y1) - 3 * x1 ^ 2 * (x1 - x1) = 0 := by
  ring

end R199_j0_1
