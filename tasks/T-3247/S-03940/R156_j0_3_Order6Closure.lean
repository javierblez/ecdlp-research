import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R156_j0.3: G_6 Order-6 Cyclic Closure (-β)^3 = -1 and (-β)^6 = 1
Over any commutative ring `R`, if `β^2 + β + 1 = 0`, then
`(-β)^3 = -1` and `(-β)^6 = 1`.
-/

theorem g6_order6_cyclic_closure {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    ((-β) ^ 3 = -1) ∧ ((-β) ^ 6 = 1) := by
  have h3 : (-β) ^ 3 = -1 := by
    calc (-β) ^ 3 = -1 - (β - 1) * (β ^ 2 + β + 1) := by ring
      _ = -1 - (β - 1) * 0 := by rw [hβ]
      _ = -1 := by ring
  refine ⟨h3, ?_⟩
  calc (-β) ^ 6 = ((-β) ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [h3]
    _ = 1 := by ring
