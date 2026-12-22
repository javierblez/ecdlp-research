import Mathlib.Tactic

namespace ECDLP.R256J0

/-- Complex 2-multiplication squaring identity in `F_{p^2} = F_p[u] / (u^2 + 1)`:
    given `u^2 = -1`, `(a0 + a1*u)^2 = (a0 + a1)*(a0 - a1) + (2*a0*a1)*u`. -/
theorem fp2_complex_square {R : Type*} [CommRing R]
    (a0 a1 u : R)
    (hu2 : u ^ 2 = -1) :
    (a0 + a1 * u) ^ 2 = (a0 + a1) * (a0 - a1) + (2 * a0 * a1) * u := by
  linear_combination a1 ^ 2 * hu2

end ECDLP.R256J0
