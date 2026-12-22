import Mathlib.Tactic

namespace TateCompleteFactor

theorem tate_k12_complete_factor {R : Type*} [CommRing R] (q : R) :
    q ^ 12 - 1 = (q ^ 6 - 1) * (q ^ 2 + 1) * (q ^ 4 - q ^ 2 + 1) := by
  ring

end TateCompleteFactor
