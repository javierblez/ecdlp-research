import Mathlib.Tactic

namespace ECDLP.R254

/-- Two-signature key elimination in the HNP lattice:
    from `k1 - t1 * d - u1 = c1 * n` and `k2 - t2 * d - u2 = c2 * n`,
    eliminating `d` yields `t2 * (k1 - u1) - t1 * (k2 - u2) = (t2 * c1 - t1 * c2) * n`. -/
theorem hnp_two_sig_eliminate_key {R : Type*} [CommRing R]
    (k1 k2 t1 t2 u1 u2 c1 c2 d n : R)
    (h1 : k1 - t1 * d - u1 = c1 * n)
    (h2 : k2 - t2 * d - u2 = c2 * n) :
    t2 * (k1 - u1) - t1 * (k2 - u2) = (t2 * c1 - t1 * c2) * n := by
  linear_combination t2 * h1 - t1 * h2

end ECDLP.R254
