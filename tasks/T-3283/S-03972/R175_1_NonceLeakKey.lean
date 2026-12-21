import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R175.1: ECDSA Known-Nonce Private-Key Recovery
Over any commutative ring `R`, if `s * k = z + r * d`, then `r * d = s * k - z`.
-/

theorem ecdsa_known_nonce_recovery {R : Type*} [CommRing R] (s k r z d : R)
    (hsig : s * k = z + r * d) :
    r * d = s * k - z := by
  calc r * d = (z + r * d) - z := by ring
    _ = s * k - z := by rw [← hsig]
