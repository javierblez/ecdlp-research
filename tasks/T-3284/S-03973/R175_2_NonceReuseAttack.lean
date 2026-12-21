import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R175.2: ECDSA Nonce-Reuse Private-Key & Nonce Recovery Attack
Over any commutative ring `R`, if `s1 * k = z1 + r * d` and `s2 * k = z2 + r * d`,
then `(s1 - s2) * k = z1 - z2` and `(s1 - s2) * (r * d) = s2 * z1 - s1 * z2`.
-/

theorem ecdsa_nonce_reuse_attack {R : Type*} [CommRing R] (s1 s2 k r z1 z2 d : R)
    (h1 : s1 * k = z1 + r * d) (h2 : s2 * k = z2 + r * d) :
    ((s1 - s2) * k = z1 - z2) ∧
    ((s1 - s2) * (r * d) = s2 * z1 - s1 * z2) := by
  constructor
  · calc (s1 - s2) * k = s1 * k - s2 * k := by ring
      _ = (z1 + r * d) - (z2 + r * d) := by rw [h1, h2]
      _ = z1 - z2 := by ring
  · calc (s1 - s2) * (r * d) = s1 * (z2 + r * d) - s2 * (z1 + r * d) + (s2 * z1 - s1 * z2) := by ring
      _ = s1 * (s2 * k) - s2 * (s1 * k) + (s2 * z1 - s1 * z2) := by rw [← h2, ← h1]
      _ = s2 * z1 - s1 * z2 := by ring
