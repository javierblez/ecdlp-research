import Mathlib.Tactic

namespace ECDLP.R261J0

/-- Exact Barrett reciprocal-approximation error decomposition (foundation of the `r < 3*n` bound):
    given `b2 = b1 * b3`, `b2 = mu * n + eps`, `x = q_hi * b1 + x_lo`, and `q_hi * mu = q_hat * b3 + rem_q`,
    we have `b2 * (x - q_hat * n) = b2 * x_lo + q_hi * b1 * eps + b1 * rem_q * n`. -/
theorem barrett_error_decomp {R : Type*} [CommRing R]
    (x x_lo q_hi q_hat rem_q mu eps n b1 b2 b3 : R)
    (hb : b2 = b1 * b3)
    (hmu : b2 = mu * n + eps)
    (hx : x = q_hi * b1 + x_lo)
    (hq : q_hi * mu = q_hat * b3 + rem_q) :
    b2 * (x - q_hat * n) = b2 * x_lo + q_hi * b1 * eps + b1 * rem_q * n := by
  linear_combination b2 * hx - q_hat * n * hb + q_hi * b1 * hmu + b1 * n * hq

end ECDLP.R261J0
