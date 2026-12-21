import Mathlib.Tactic.Ring

namespace R199_j0_3

/-- Denominator-cleared chord line L_{P,Q}(x,y) = (x2 - x1)*(y - y1) - (y2 - y1)*(x - x1)
    vanishes at both P=(x1,y1) and Q=(x2,y2) over any CommRing. -/
theorem chord_line_vanishes_at_P_Q {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    (x2 - x1) * (y1 - y1) - (y2 - y1) * (x1 - x1) = 0 ∧
    (x2 - x1) * (y2 - y1) - (y2 - y1) * (x2 - x1) = 0 := by
  constructor <;> ring

end R199_j0_3
