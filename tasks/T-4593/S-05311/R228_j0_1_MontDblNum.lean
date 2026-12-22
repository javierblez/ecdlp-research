import Mathlib.Tactic

namespace MontgomeryDblNum

theorem montgomery_dbl_x_num {R : Type*} [CommRing R] (X Z : R) :
    (X + Z) ^ 2 * (X - Z) ^ 2 = (X ^ 2 - Z ^ 2) ^ 2 := by
  ring

end MontgomeryDblNum
