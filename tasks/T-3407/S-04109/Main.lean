import Mathlib

theorem ecdsa_affine_nonce_elimination {R : Type*} [CommRing R]
    (s1 s2 k1 z1 z2 r1 r2 d a b : R)
    (h1 : s1 * k1 = z1 + r1 * d) (h2 : s2 * (a * k1 + b) = z2 + r2 * d) :
    (r2 * s1 - a * r1 * s2) * k1 = r2 * z1 - r1 * z2 + r1 * s2 * b := by
  linear_combination r2 * h1 - r1 * h2
