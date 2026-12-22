import Mathlib.Tactic

namespace J0Tors3Y

theorem j0_torsion3_y_eq {R : Type*} [CommRing R]
    (b x y : R) (hon : y ^ 2 = x ^ 3 + b) (ht : x ^ 3 + 4 * b = 0) :
    y ^ 2 + 3 * b = 0 := by
  linear_combination hon + ht

end J0Tors3Y
