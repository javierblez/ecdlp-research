import Mathlib

namespace T0104_R105_2

/-- Exact ECDSA affine-nonce key recovery over any commutative ring `R`:
If two ephemeral nonces satisfy any known affine relation `k2 = a * k1 + b` (e.g. LCG PRNG),
eliminating `k1` and `k2` yields a closed-form linear equation for the private key `d`. -/
theorem ecdsa_affine_nonce_recovery {R : Type*} [CommRing R]
    (k1 k2 d r1 r2 z1 z2 s1 s2 a b : R)
    (h1 : s1 * k1 = z1 + r1 * d)
    (h2 : s2 * k2 = z2 + r2 * d)
    (haff : k2 = a * k1 + b) :
    (s1 * r2 - a * s2 * r1) * d = a * s2 * z1 - s1 * z2 + s1 * s2 * b := by
  linear_combination (a * s2) * h1 - s1 * h2 + (s1 * s2) * haff

end T0104_R105_2
