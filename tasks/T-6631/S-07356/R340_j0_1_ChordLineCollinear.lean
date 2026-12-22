import Mathlib.Tactic

namespace ECDLP.R340J0

/-- Exact Miller chord-line cubic intersection identity on `j = 0`: `(x-x1)*(x-x2)*(x-(m^2-x1-x2))` expansion. -/
theorem j0_miller_chord_vieta {R : Type*} [CommRing R] (x x1 x2 m : R) :
    let x3 := m ^ 2 - x1 - x2
    (x - x1) * (x - x2) * (x - x3) =
      x ^ 3 - m ^ 2 * x ^ 2 + (x1 * x2 + (x1 + x2) * x3) * x - x1 * x2 * x3 := by
  dsimp only
  ring

end ECDLP.R340J0
