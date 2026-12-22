import Mathlib.Tactic

namespace ECDLP.R256J0

/-- Karatsuba 3-multiplication identity in `F_{p^2} = F_p[u] / (u^2 + 1)`:
    given `u^2 = -1`, `(a0 + a1*u) * (b0 + b1*u) = (a0*b0 - a1*b1) + ((a0 + a1)*(b0 + b1) - a0*b0 - a1*b1)*u`. -/
theorem fp2_karatsuba_mul {R : Type*} [CommRing R]
    (a0 a1 b0 b1 u : R)
    (hu2 : u ^ 2 = -1) :
    (a0 + a1 * u) * (b0 + b1 * u) =
      (a0 * b0 - a1 * b1) + ((a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1) * u := by
  linear_combination a1 * b1 * hu2

end ECDLP.R256J0
