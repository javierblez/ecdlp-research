import Mathlib

namespace T0104_R105_1

/-- Exact ECDSA nonce-reuse key recovery over any commutative ring `R`:
Reusing the same ephemeral nonce `k` across two signatures `(r, s1)` on hash `z1` and
`(r, s2)` on hash `z2` determines both `k` and the private key `d` in closed algebraic form. -/
theorem ecdsa_nonce_reuse_recovery {R : Type*} [CommRing R] (k d r z1 z2 s1 s2 : R)
    (h1 : s1 * k = z1 + r * d) (h2 : s2 * k = z2 + r * d) :
    (s1 - s2) * k = z1 - z2 ∧ r * (s1 - s2) * d = s2 * z1 - s1 * z2 := by
  constructor
  · linear_combination h1 - h2
  · linear_combination s2 * h1 - s1 * h2

end T0104_R105_1
