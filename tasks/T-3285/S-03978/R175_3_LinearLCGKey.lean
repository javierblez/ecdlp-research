import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R175.3: ECDSA Linear-LCG Nonce-Relation Private-Key Recovery
Over any commutative ring `R`, if `s1 * k1 = z1 + r1 * d` and
`s2 * (a * k1 + b) = z2 + r2 * d`, then
`(s2*a*r1 - s1*r2)*d = s1*z2 - s2*a*z1 - s1*s2*b`.
-/

theorem ecdsa_linear_lcg_recovery {R : Type*} [CommRing R] (s1 s2 k1 r1 r2 z1 z2 d a b : R)
    (h1 : s1 * k1 = z1 + r1 * d) (h2 : s2 * (a * k1 + b) = z2 + r2 * d) :
    (s2 * a * r1 - s1 * r2) * d = s1 * z2 - s2 * a * z1 - s1 * s2 * b := by
  calc (s2 * a * r1 - s1 * r2) * d
      = s2 * a * (z1 + r1 * d) - s1 * (z2 + r2 * d) + (s1 * z2 - s2 * a * z1) := by ring
    _ = s2 * a * (s1 * k1) - s1 * (s2 * (a * k1 + b)) + (s1 * z2 - s2 * a * z1) := by rw [← h1, ← h2]
    _ = s1 * z2 - s2 * a * z1 - s1 * s2 * b := by ring
