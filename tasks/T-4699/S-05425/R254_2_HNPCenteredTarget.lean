import Mathlib.Tactic

namespace ECDLP.R254

/-- Centered biased-nonce lattice target equation:
    setting `k = b_half + e`, `t = s_inv * r`, and `u = s_inv * h - b_half`,
    the linearized HNP equation yields `e - t * d - u = (s_inv * m - q * k) * n`. -/
theorem hnp_centered_lattice_target {R : Type*} [CommRing R]
    (k b_half e t u d s_inv r h m q n : R)
    (hk : k = b_half + e)
    (ht : t = s_inv * r)
    (hu : u = s_inv * h - b_half)
    (hlin : k = s_inv * h + (s_inv * r) * d + (s_inv * m - q * k) * n) :
    e - t * d - u = (s_inv * m - q * k) * n := by
  linear_combination hlin - hk - d * ht - hu

end ECDLP.R254
