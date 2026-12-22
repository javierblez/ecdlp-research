import Mathlib.Tactic

namespace ECDLP.R263J0

/-- Parametric prime-sum identity for j=0 2-cycles sharing CM coordinate `y`:
    given `4*p = t_p^2 + 3*y^2`, `4*q = t_q^2 + 3*y^2`, and `t_p + t_q = 2`,
    we have `4 * (p + q) = 2 * (t_p - 1)^2 + 2 + 6 * y^2`. -/
theorem pasta_cycle_prime_sum_param {R : Type*} [CommRing R]
    (p q t_p t_q y : R)
    (hcmp : 4 * p = t_p ^ 2 + 3 * y ^ 2)
    (hcmq : 4 * q = t_q ^ 2 + 3 * y ^ 2)
    (hsum : t_p + t_q = 2) :
    4 * (p + q) = 2 * (t_p - 1) ^ 2 + 2 + 6 * y ^ 2 := by
  linear_combination hcmp + hcmq + (t_q - t_p + 2) * hsum

end ECDLP.R263J0
