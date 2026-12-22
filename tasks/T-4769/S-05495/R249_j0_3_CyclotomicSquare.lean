import Mathlib.Tactic

namespace ECDLP.R249J0

/-- Cyclotomic squaring identity in `F_{p^12} = F_{p^6}[w] / (w^2 - v)`:
    for any unitary element (`w^2 = v` and `a^2 - v * b^2 = 1`),
    `(a + b * w)^2 = (2 * a^2 - 1) + (2 * a * b) * w`. -/
theorem fp12_cyclotomic_square {R : Type*} [CommRing R]
    (a b w v : R)
    (hw2 : w ^ 2 = v)
    (hnorm : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) ^ 2 = (2 * a ^ 2 - 1) + (2 * a * b) * w := by
  linear_combination b ^ 2 * hw2 - hnorm

end ECDLP.R249J0
