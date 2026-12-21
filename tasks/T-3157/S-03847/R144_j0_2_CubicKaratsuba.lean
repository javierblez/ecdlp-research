import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R144_j0.2: F_{p^6} 6-Multiplication Karatsuba Cross-Term Identities
Over any commutative ring `R`, the three Karatsuba cross-terms recover
`a0*b1 + a1*b0`, `a0*b2 + a2*b0`, and `a1*b2 + a2*b1` in 6 multiplications.
-/

theorem fp6_karatsuba_6mul {R : Type*} [CommRing R] (a0 a1 a2 b0 b1 b2 : R) :
    ((a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1 = a0 * b1 + a1 * b0) ∧
    ((a0 + a2) * (b0 + b2) - a0 * b0 - a2 * b2 = a0 * b2 + a2 * b0) ∧
    ((a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2 = a1 * b2 + a2 * b1) := by
  exact ⟨by ring, by ring, by ring⟩
