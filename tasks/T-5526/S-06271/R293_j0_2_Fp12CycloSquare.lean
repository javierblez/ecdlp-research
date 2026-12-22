import Mathlib.Tactic

namespace ECDLP.R293J0

/-- Granger-Scott cyclotomic squaring `(a + b*w)^2 = (2*a^2 - 1) + (2*a*b)*w` in the unitary subgroup `a^2 - v*b^2 = 1`. -/
theorem j0_fp12_cyclo_square {R : Type*} [CommRing R]
    (a b w v : R) (hw : w ^ 2 = v) (hun : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) ^ 2 = (2 * a ^ 2 - 1) + (2 * a * b) * w := by
  linear_combination b ^ 2 * hw - hun

end ECDLP.R293J0
