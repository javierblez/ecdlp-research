import Mathlib.Tactic

namespace J0ChordSecant

theorem j0_chord_secant_identity {R : Type*} [CommRing R]
    (x1 y1 x2 y2 b : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    (y2 - y1) * (y2 + y1) = (x2 - x1) * (x2 ^ 2 + x2 * x1 + x1 ^ 2) := by
  linear_combination h2 - h1

end J0ChordSecant
