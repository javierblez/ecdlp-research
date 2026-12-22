import Mathlib.Tactic

namespace EdwardsZeroDDbl

theorem edwards_zero_d_denom {R : Type*} [CommRing R]
    (a d x y : R) (hon : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    1 - d * x ^ 2 * y ^ 2 = 2 - a * x ^ 2 - y ^ 2 := by
  linear_combination hon

end EdwardsZeroDDbl
