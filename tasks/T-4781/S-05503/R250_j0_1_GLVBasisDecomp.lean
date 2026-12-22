import Mathlib.Tactic

namespace ECDLP.R250J0

/-- GLV 2D lattice scalar decomposition identity:
    given short kernel vectors `(a1, b1)` and `(a2, b2)` with `a1 + b1*lam = c1*n` and `a2 + b2*lam = c2*n`,
    rounding `(q1, q2)` defines `k1 = k - q1*a1 - q2*a2` and `k2 = -q1*b1 - q2*b2`
    satisfying `k1 + k2 * lam - k = -(q1 * c1 + q2 * c2) * n`. -/
theorem glv_lattice_decomp_cong {R : Type*} [CommRing R]
    (k k1 k2 q1 q2 a1 b1 a2 b2 lam c1 c2 n : R)
    (hv1 : a1 + b1 * lam = c1 * n)
    (hv2 : a2 + b2 * lam = c2 * n)
    (hk1 : k1 = k - q1 * a1 - q2 * a2)
    (hk2 : k2 = -q1 * b1 - q2 * b2) :
    k1 + k2 * lam - k = -(q1 * c1 + q2 * c2) * n := by
  linear_combination hk1 + lam * hk2 - q1 * hv1 - q2 * hv2

end ECDLP.R250J0
