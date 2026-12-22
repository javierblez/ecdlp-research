import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R222_1

/-- ECDSA nonce-reuse nonce recovery over any CommRing:
    s1*k = z1 + r*d and s2*k = z2 + r*d imply (s1 - s2)*k = z1 - z2. -/
theorem ecdsa_nonce_reuse_k {R : Type*} [CommRing R] (k d r s1 s2 z1 z2 : R)
    (h1 : s1 * k = z1 + r * d) (h2 : s2 * k = z2 + r * d) :
    (s1 - s2) * k = z1 - z2 := by
  linear_combination h1 - h2

end R222_1
