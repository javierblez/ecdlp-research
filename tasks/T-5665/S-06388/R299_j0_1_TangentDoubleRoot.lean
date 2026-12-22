import Mathlib.Tactic

namespace ECDLP.R299J0

/-- Exact Miller tangent-line divisor factorization on `j = 0`: `div(L_T) = 2(T) + (-2T) - 3(O)`. -/
theorem j0_miller_tangent_factor {R : Type*} [CommRing R]
    (x x0 y0 b lam : R)
    (h0 : y0 ^ 2 = x0 ^ 3 + b)
    (hlam : 2 * y0 * lam = 3 * x0 ^ 2) :
    (lam * (x - x0) + y0) ^ 2 - (x ^ 3 + b) = -(x - x0) ^ 2 * (x - (lam ^ 2 - 2 * x0)) := by
  linear_combination h0 + (x - x0) * hlam

end ECDLP.R299J0
