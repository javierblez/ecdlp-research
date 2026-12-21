import Mathlib

theorem hnp_two_signature_elimination {R : Type*} [CommRing R]
    (s1 s2 k1 k2 z1 z2 r1 r2 d m1 m2 n : R)
    (h1 : s1 * k1 = z1 + r1 * d + m1 * n) (h2 : s2 * k2 = z2 + r2 * d + m2 * n) :
    r2 * (s1 * k1 - z1) - r1 * (s2 * k2 - z2) = (r2 * m1 - r1 * m2) * n := by
  linear_combination r2 * h1 - r1 * h2
