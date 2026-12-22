import Mathlib.Tactic

namespace ECDLP.R258

/-- Uniqueness of the discrete-log root for a non-parallel GGM collision pair:
    if `(a1 + b1*x) - (a2 + b2*x) = m * n` and `b_inv * (b1 - b2) = 1 + q * n`,
    then `x + b_inv * (a1 - a2) = (b_inv * m - q * x) * n`. -/
theorem shoup_ggm_unique_root {R : Type*} [CommRing R]
    (a1 b1 a2 b2 x b_inv m q n : R)
    (hcoll : (a1 + b1 * x) - (a2 + b2 * x) = m * n)
    (hinv : b_inv * (b1 - b2) = 1 + q * n) :
    x + b_inv * (a1 - a2) = (b_inv * m - q * x) * n := by
  linear_combination b_inv * hcoll - x * hinv

end ECDLP.R258
