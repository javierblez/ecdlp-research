import Mathlib.Tactic

namespace ECDLP.R263

/-- Repeated-nonce ECDSA nonce recovery:
    if `k * s1 = z1 + r * d` and `k * s2 = z2 + r * d`, then `k * (s1 - s2) = z1 - z2`. -/
theorem ecdsa_nonce_reuse_diff {R : Type*} [CommRing R]
    (k s1 s2 z1 z2 r d : R)
    (h1 : k * s1 = z1 + r * d)
    (h2 : k * s2 = z2 + r * d) :
    k * (s1 - s2) = z1 - z2 := by
  linear_combination h1 - h2

end ECDLP.R263
