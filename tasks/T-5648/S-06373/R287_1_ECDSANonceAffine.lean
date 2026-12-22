import Mathlib.Tactic

namespace ECDLP.R287

/-- ECDSA nonce affine relation `k = s_inv * h + s_inv * r * d` from `s * k = h + r * d` and `s * s_inv = 1`. -/
theorem ecdsa_nonce_affine {R : Type*} [CommRing R]
    (s s_inv k h r d : R)
    (hs : s * k = h + r * d)
    (hinv : s * s_inv = 1) :
    k = s_inv * h + s_inv * r * d := by
  linear_combination -k * hinv + s_inv * hs

end ECDLP.R287
