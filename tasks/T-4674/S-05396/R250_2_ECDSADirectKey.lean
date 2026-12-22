import Mathlib.Tactic

namespace ECDSADirectKey

theorem ecdsa_nonce_reuse_direct_d {R : Type*} [CommRing R]
    (s1 s2 k z1 z2 r d : R)
    (h1 : s1 * k = z1 + r * d) (h2 : s2 * k = z2 + r * d) :
    r * (s1 - s2) * d = s2 * z1 - s1 * z2 := by
  linear_combination s2 * h1 - s1 * h2

end ECDSADirectKey
