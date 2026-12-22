import Mathlib.Tactic

namespace J0NAFNegCarry

theorem naf_neg_carry_elim {R : Type*} [CommRing R] (q : R) :
    2 * (2 * q - 1) - 1 = 4 * (q - 1) + 1 := by
  ring

end J0NAFNegCarry
