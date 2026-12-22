import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R222_2

/-- Direct ECDSA private-key extraction from nonce reuse over any CommRing:
    s1*k = z1 + r*d and s2*k = z2 + r*d imply r*(s1 - s2)*d = s2*z1 - s1*z2. -/
theorem ecdsa_nonce_reuse_d {R : Type*} [CommRing R] (k d r s1 s2 z1 z2 : R)
    (h1 : s1 * k = z1 + r * d) (h2 : s2 * k = z2 + r * d) :
    r * (s1 - s2) * d = s2 * z1 - s1 * z2 := by
  linear_combination s2 * h1 - s1 * h2

end R222_2
