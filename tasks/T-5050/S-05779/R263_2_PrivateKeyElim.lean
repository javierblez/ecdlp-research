import Mathlib.Tactic

namespace ECDLP.R263

/-- Direct repeated-nonce ECDSA private-key elimination:
    if `k * s1 = z1 + r * d` and `k * s2 = z2 + r * d`, then `r * d * (s1 - s2) = s2 * z1 - s1 * z2`. -/
theorem ecdsa_nonce_reuse_key_elim {R : Type*} [CommRing R]
    (k s1 s2 z1 z2 r d : R)
    (h1 : k * s1 = z1 + r * d)
    (h2 : k * s2 = z2 + r * d) :
    r * d * (s1 - s2) = s2 * z1 - s1 * z2 := by
  linear_combination s2 * h1 - s1 * h2

end ECDLP.R263
