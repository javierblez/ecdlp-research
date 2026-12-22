import Mathlib.Tactic

namespace MontgomeryDiffAddNum

theorem montgomery_diff_add_num {R : Type*} [CommRing R] (XP ZP XQ ZQ : R) :
    (XP - ZP) * (XQ + ZQ) + (XP + ZP) * (XQ - ZQ) = 2 * (XP * XQ - ZP * ZQ) := by
  ring

end MontgomeryDiffAddNum
