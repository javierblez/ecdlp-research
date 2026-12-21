import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R166.1: 2-Element Montgomery Batch-Inversion Identity
Over any commutative ring `R`, if `(a * b) * inv2 = 1`, then
`a * (b * inv2) = 1` and `b * (a * inv2) = 1`.
-/

theorem montgomery_batch2_inv {R : Type*} [CommRing R] (a b inv2 : R)
    (h : (a * b) * inv2 = 1) :
    (a * (b * inv2) = 1) ∧ (b * (a * inv2) = 1) := by
  constructor
  · calc a * (b * inv2) = (a * b) * inv2 := by ring
      _ = 1 := h
  · calc b * (a * inv2) = (a * b) * inv2 := by ring
      _ = 1 := h
