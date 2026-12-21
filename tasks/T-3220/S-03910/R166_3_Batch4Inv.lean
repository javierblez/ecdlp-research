import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R166.3: 4-Element Montgomery Batch-Inversion Identity
Over any commutative ring `R`, if `(a * b * c * d) * inv4 = 1`, then each of
`a, b, c, d` has its explicit batch-inverted reciprocal.
-/

theorem montgomery_batch4_inv {R : Type*} [CommRing R] (a b c d inv4 : R)
    (h : (a * b * c * d) * inv4 = 1) :
    (a * (b * c * d * inv4) = 1) ∧ (b * (a * c * d * inv4) = 1) ∧
    (c * (a * b * d * inv4) = 1) ∧ (d * (a * b * c * inv4) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc a * (b * c * d * inv4) = (a * b * c * d) * inv4 := by ring
      _ = 1 := h
  · calc b * (a * c * d * inv4) = (a * b * c * d) * inv4 := by ring
      _ = 1 := h
  · calc c * (a * b * d * inv4) = (a * b * c * d) * inv4 := by ring
      _ = 1 := h
  · calc d * (a * b * c * inv4) = (a * b * c * d) * inv4 := by ring
      _ = 1 := h
