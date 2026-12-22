import Mathlib.Tactic

namespace ECDLP.R270J0

/-- Compact cubic-shift form of the j=0 tripling abscissa numerator:
    `x^9 - 96*b*x^6 + 48*b^2*x^3 + 64*b^3 = (x^3 + 4*b)^3 - 108*b*x^6`. -/
theorem j0_tripling_compact_num {R : Type*} [CommRing R]
    (x b : R) :
    x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3 =
      (x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6 := by
  ring

end ECDLP.R270J0
