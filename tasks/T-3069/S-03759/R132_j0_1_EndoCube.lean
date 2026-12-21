import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R132_j0.1: j=0 Endomorphism Cube Unity & Ramified Norm (1 - lam)*(1 - lam^2) = 3
Over any commutative ring `R`, if `lam^2 + lam + 1 = 0`, then `lam^3 = 1`
and `(1 - lam) * (1 - lam^2) = 3`.
-/

theorem endo_cube_unity {R : Type*} [CommRing R] (lam : R)
    (h : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 ∧ (1 - lam) * (1 - lam ^ 2) = 3 := by
  have hcube : lam ^ 3 = 1 := by
    calc lam ^ 3 = (lam - 1) * (lam ^ 2 + lam + 1) + 1 := by ring
      _ = (lam - 1) * 0 + 1 := by rw [h]
      _ = 1 := by ring
  refine ⟨hcube, ?_⟩
  calc (1 - lam) * (1 - lam ^ 2)
      = 1 - lam - lam ^ 2 + lam ^ 3 := by ring
    _ = 1 - lam - lam ^ 2 + 1 := by rw [hcube]
    _ = 3 - (lam ^ 2 + lam + 1) := by ring
    _ = 3 - 0 := by rw [h]
    _ = 3 := by ring
