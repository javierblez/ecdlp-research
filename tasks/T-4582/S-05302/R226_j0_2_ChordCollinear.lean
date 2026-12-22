import Mathlib.Tactic

namespace J0ChordCollinear

theorem j0_chord_collinearity {R : Type*} [CommRing R]
    (x1 y1 x2 y2 lam : R) (hlam : lam * (x2 - x1) = y2 - y1) :
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    lam * (x3 - x1) + y1 = -y3 ∧ lam * (x3 - x2) + y2 = -y3 := by
  dsimp only
  constructor
  · ring
  · linear_combination -hlam

end J0ChordCollinear
