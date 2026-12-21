import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R166.2: 3-Element Montgomery Batch-Inversion Identity
Over any commutative ring `R`, if `(a * b * c) * inv3 = 1`, then
`a * (b * c * inv3) = 1`, `b * (a * c * inv3) = 1`, and `c * (a * b * inv3) = 1`.
-/

theorem montgomery_batch3_inv {R : Type*} [CommRing R] (a b c inv3 : R)
    (h : (a * b * c) * inv3 = 1) :
    (a * (b * c * inv3) = 1) ∧ (b * (a * c * inv3) = 1) ∧ (c * (a * b * inv3) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · calc a * (b * c * inv3) = (a * b * c) * inv3 := by ring
      _ = 1 := h
  · calc b * (a * c * inv3) = (a * b * c) * inv3 := by ring
      _ = 1 := h
  · calc c * (a * b * inv3) = (a * b * c) * inv3 := by ring
      _ = 1 := h
