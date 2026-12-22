import Mathlib.Tactic

namespace J0ChordVieta

theorem j0_chord_vieta_sum {R : Type*} [CommRing R] (x1 x2 lam : R) :
    let x3 := lam ^ 2 - x1 - x2
    x1 + x2 + x3 = lam ^ 2 := by
  dsimp only
  ring

end J0ChordVieta
