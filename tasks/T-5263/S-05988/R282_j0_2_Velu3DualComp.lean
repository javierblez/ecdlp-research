import Mathlib.Tactic

namespace ECDLP.R282J0

/-- Dual 3-isogeny composition `phi_hat o phi = [3]` numerator identity on j=0 curves:
    `(x^3 + 4*b)^3 - 108*b*x^6 = x^9 - 96*b*x^6 + 48*b^2*x^3 + 64*b^3`. -/
theorem j0_velu_3isogeny_dual_comp {R : Type*} [CommRing R]
    (x b : R) :
    ((x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6) =
      x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3 := by
  ring

end ECDLP.R282J0
