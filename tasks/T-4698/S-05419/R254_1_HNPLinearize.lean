import Mathlib.Tactic

namespace ECDLP.R254

/-- Linearized ECDSA Hidden Number Problem (HNP) congruence:
    given `s * k = h + r * d + m * n` and `s_inv * s = 1 + q * n`,
    we obtain `k = s_inv * h + (s_inv * r) * d + (s_inv * m - q * k) * n`. -/
theorem hnp_linearized_congruence {R : Type*} [CommRing R]
    (s s_inv k h r d m q n : R)
    (hsig : s * k = h + r * d + m * n)
    (hinv : s_inv * s = 1 + q * n) :
    k = s_inv * h + (s_inv * r) * d + (s_inv * m - q * k) * n := by
  linear_combination s_inv * hsig - k * hinv

end ECDLP.R254
