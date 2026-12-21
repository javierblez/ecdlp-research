import Mathlib.Tactic.Ring

namespace R201_2

def chord_line (x1 y1 x2 y2 x y : ℤ) : ℤ := (x2 - x1) * (y - y1) - (y2 - y1) * (x - x1)

/-- Miller's algorithm chord line through (x1, y1) and (x2, y2) vanishes at both endpoints. -/
theorem miller_chord_vanishes (x1 y1 x2 y2 : ℤ) :
    chord_line x1 y1 x2 y2 x1 y1 = 0 ∧ chord_line x1 y1 x2 y2 x2 y2 = 0 := by
  unfold chord_line
  exact ⟨by ring, by ring⟩

end R201_2
