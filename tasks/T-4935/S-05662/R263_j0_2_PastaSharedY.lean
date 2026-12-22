import Mathlib.Tactic

namespace ECDLP.R263J0

/-- Shared CM `y`-coordinate theorem for every j=0 2-cycle (Pallas / Vesta):
    given `4*p = t_p^2 + 3*y_p^2`, `4*q = t_q^2 + 3*y_q^2`, `t_p + t_q = 2`, and `t_p - t_q = 2*(p - q)`,
    the CM `y`-coordinates satisfy `3 * (y_p^2 - y_q^2) = 0`. -/
theorem pasta_cycle_shared_cm_y {R : Type*} [CommRing R]
    (p q t_p t_q y_p y_q : R)
    (hcmp : 4 * p = t_p ^ 2 + 3 * y_p ^ 2)
    (hcmq : 4 * q = t_q ^ 2 + 3 * y_q ^ 2)
    (hsum : t_p + t_q = 2)
    (hdiff : t_p - t_q = 2 * (p - q)) :
    3 * (y_p ^ 2 - y_q ^ 2) = 0 := by
  linear_combination hcmq - hcmp - (t_p - t_q) * hsum - 2 * hdiff

end ECDLP.R263J0
