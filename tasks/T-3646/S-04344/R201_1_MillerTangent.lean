import Mathlib.Tactic.Ring

namespace R201_1

def tangent_line (x1 y1 lam x y : ℤ) : ℤ := y - y1 - lam * (x - x1)

/-- Miller's algorithm tangent line l_{T,T}(x,y) = y - y1 - lam*(x - x1) vanishes at (x1, y1). -/
theorem miller_tangent_vanishes (x1 y1 lam : ℤ) :
    tangent_line x1 y1 lam x1 y1 = 0 := by
  unfold tangent_line
  ring

end R201_1
