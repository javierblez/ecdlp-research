import Mathlib.Tactic

namespace EdwardsNegSym

theorem edwards_neg_invariance {R : Type*} [CommRing R] (a d x y : R) :
    a * (-x) ^ 2 + y ^ 2 = a * x ^ 2 + y ^ 2 ∧
    1 + d * (-x) ^ 2 * y ^ 2 = 1 + d * x ^ 2 * y ^ 2 := by
  constructor <;> ring

end EdwardsNegSym
