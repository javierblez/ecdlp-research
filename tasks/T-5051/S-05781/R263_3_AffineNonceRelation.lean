import Mathlib.Tactic

namespace ECDLP.R263

/-- Generalized affine nonce-relation ECDSA key recovery (`k2 = a * k1 + b`):
    eliminating `k1, k2` yields `(a * r1 * s2 - r2 * s1) * d = s1 * z2 - a * s2 * z1 - b * s1 * s2`. -/
theorem ecdsa_affine_nonce_key_elim {R : Type*} [CommRing R]
    (k1 k2 a b s1 s2 z1 z2 r1 r2 d : R)
    (haff : k2 = a * k1 + b)
    (h1 : k1 * s1 = z1 + r1 * d)
    (h2 : k2 * s2 = z2 + r2 * d) :
    (a * r1 * s2 - r2 * s1) * d = s1 * z2 - a * s2 * z1 - b * s1 * s2 := by
  linear_combination s1 * h2 - (a * s2) * h1 - (s1 * s2) * haff

end ECDLP.R263
