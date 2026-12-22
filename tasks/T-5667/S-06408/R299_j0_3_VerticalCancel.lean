import Mathlib.Tactic

namespace ECDLP.R299J0

/-- Exact Miller vertical-line factorization `(y - yR)*(y + yR) = (x - xR)*(x^2 + x*xR + xR^2)` on `j = 0`. -/
theorem j0_miller_vertical_factor {R : Type*} [CommRing R]
    (x y xR yR b : R)
    (hcur : y ^ 2 = x ^ 3 + b)
    (hR : yR ^ 2 = xR ^ 3 + b) :
    (y - yR) * (y + yR) = (x - xR) * (x ^ 2 + x * xR + xR ^ 2) := by
  linear_combination hcur - hR

end ECDLP.R299J0
