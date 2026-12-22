import Mathlib.Tactic

namespace MontgomeryDiffAddDen

theorem montgomery_diff_add_den {R : Type*} [CommRing R] (XP ZP XQ ZQ : R) :
    (XP - ZP) * (XQ + ZQ) - (XP + ZP) * (XQ - ZQ) = 2 * (XP * ZQ - ZP * XQ) := by
  ring

end MontgomeryDiffAddDen
