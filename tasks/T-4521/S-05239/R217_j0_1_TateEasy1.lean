import Mathlib.Tactic

namespace TateFinalExpEasy1

theorem tate_easy_part_split {R : Type*} [CommRing R] (q : R) :
    q ^ 12 - 1 = (q ^ 6 - 1) * (q ^ 6 + 1) := by
  ring

end TateFinalExpEasy1
