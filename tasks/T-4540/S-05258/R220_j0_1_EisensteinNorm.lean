import Mathlib.Tactic

namespace J0EisensteinNormDef

theorem eisenstein_norm_eq {R : Type*} [CommRing R]
    (w a b : R) (hw : w ^ 2 + w + 1 = 0) :
    (a + b * w) * (a + b * w ^ 2) = a ^ 2 - a * b + b ^ 2 := by
  have hw3 : w ^ 3 - 1 = 0 := by linear_combination (w - 1) * hw
  linear_combination a * b * hw + b ^ 2 * hw3

end J0EisensteinNormDef
