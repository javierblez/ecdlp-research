import Mathlib.Tactic

namespace TateCyclotomicSplit

theorem tate_cyclotomic_split {R : Type*} [CommRing R] (q : R) :
    q ^ 6 + 1 = (q ^ 2 + 1) * (q ^ 4 - q ^ 2 + 1) := by
  ring

end TateCyclotomicSplit
