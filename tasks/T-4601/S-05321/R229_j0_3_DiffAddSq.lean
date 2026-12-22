import Mathlib.Tactic

namespace MontgomeryDiffAddSq

theorem montgomery_diff_add_sq {R : Type*} [CommRing R] (XP ZP XQ ZQ : R) :
    ((XP - ZP) * (XQ + ZQ) + (XP + ZP) * (XQ - ZQ)) ^ 2 = 4 * (XP * XQ - ZP * ZQ) ^ 2 ∧
    ((XP - ZP) * (XQ + ZQ) - (XP + ZP) * (XQ - ZQ)) ^ 2 = 4 * (XP * ZQ - ZP * XQ) ^ 2 := by
  constructor <;> ring

end MontgomeryDiffAddSq
