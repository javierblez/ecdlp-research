import Mathlib.Tactic

namespace ECDLP.R313J0

/-- Exact `j = 0` point-tripling denominator `4 * y^2 * (x - x_{2P}) = 3 * x * (x^3 + 4 * b) = psi_3(x)`. -/
theorem j0_triple_denom_psi3 {R : Type*} [CommRing R]
    (x y b lam x2 : R)
    (hcur : y ^ 2 = x ^ 3 + b)
    (hlam : 2 * y * lam = 3 * x ^ 2)
    (hx2 : x2 = lam ^ 2 - 2 * x) :
    4 * y ^ 2 * (x - x2) = 3 * x * (x ^ 3 + 4 * b) := by
  linear_combination 12 * x * hcur - (2 * y * lam + 3 * x ^ 2) * hlam - 4 * y ^ 2 * hx2

end ECDLP.R313J0
