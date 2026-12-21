import Mathlib

theorem ecdsa_same_nonce_difference {R : Type*} [CommRing R] (s1 s2 k z1 z2 r d : R)
    (h1 : s1 * k = z1 + r * d) (h2 : s2 * k = z2 + r * d) : (s1 - s2) * k = z1 - z2 := by
  linear_combination h1 - h2
