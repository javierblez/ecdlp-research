import Mathlib.Tactic

namespace ECDLP.R281J0

/-- Exact GLV 2D Babai-rounding congruence:
    if `v11 + v12 * lam = q1 * n` and `v21 + v22 * lam = q2 * n`, then
    `(k1 + k2 * lam) - k = -(c1 * q1 + c2 * q2) * n`. -/
theorem j0_glv_babai_cong {R : Type*} [CommRing R]
    (k k1 k2 c1 c2 v11 v12 v21 v22 q1 q2 lam n : R)
    (hv1 : v11 + v12 * lam = q1 * n)
    (hv2 : v21 + v22 * lam = q2 * n)
    (hk1 : k1 = k - c1 * v11 - c2 * v21)
    (hk2 : k2 = -c1 * v12 - c2 * v22) :
    (k1 + k2 * lam) - k = -(c1 * q1 + c2 * q2) * n := by
  linear_combination hk1 + lam * hk2 - c1 * hv1 - c2 * hv2

end ECDLP.R281J0
