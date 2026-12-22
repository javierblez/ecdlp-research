import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R222_3

/-- ECDSA private-key extraction under affine-related nonces k2 = a*k1 + b over any CommRing:
    s1*k1 = z1 + r1*d, s2*k2 = z2 + r2*d, k2 = a*k1 + b imply
    (s1*r2 - a*s2*r1)*d = s2*(a*z1 + b*s1) - s1*z2. -/
theorem ecdsa_affine_nonce_d {R : Type*} [CommRing R] (k1 k2 d r1 r2 s1 s2 z1 z2 a b : R)
    (h1 : s1 * k1 = z1 + r1 * d) (h2 : s2 * k2 = z2 + r2 * d) (hk : k2 = a * k1 + b) :
    (s1 * r2 - a * s2 * r1) * d = s2 * (a * z1 + b * s1) - s1 * z2 := by
  linear_combination a * s2 * h1 - s1 * h2 + s1 * s2 * hk

end R222_3
