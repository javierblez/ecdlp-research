import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R158_j0.2: Supersingular j=0 MOV Embedding-Degree k=2 Collapse
Over any commutative ring `R`, if `n * h = p + 1`, then `p^2 - 1 = (p - 1) * h * n`.
-/

theorem supersingular_mov_k2_collapse {R : Type*} [CommRing R] (p n h : R)
    (hord : n * h = p + 1) :
    p ^ 2 - 1 = (p - 1) * h * n := by
  calc p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
    _ = (p - 1) * (n * h) := by rw [← hord]
    _ = (p - 1) * h * n := by ring
