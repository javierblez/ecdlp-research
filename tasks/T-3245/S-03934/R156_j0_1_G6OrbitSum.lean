import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R156_j0.1: G_6 Automorphism Orbit Zero-Sum & Curve Invariance on j=0 Curves
Over any commutative ring `R`, if `β^2 + β + 1 = 0`, then `x + β*x + β^2*x = 0`,
`(β*x)^3 + b = x^3 + b`, and `(β^2*x)^3 + b = x^3 + b`.
-/

theorem g6_orbit_sum_and_curve {R : Type*} [CommRing R] (β x b : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    (x + β * x + β ^ 2 * x = 0) ∧
    ((β * x) ^ 3 + b = x ^ 3 + b) ∧
    ((β ^ 2 * x) ^ 3 + b = x ^ 3 + b) := by
  have h3 : β ^ 3 = 1 := by
    calc β ^ 3 = 1 + (β - 1) * (β ^ 2 + β + 1) := by ring
      _ = 1 + (β - 1) * 0 := by rw [hβ]
      _ = 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc x + β * x + β ^ 2 * x = x * (β ^ 2 + β + 1) := by ring
      _ = x * 0 := by rw [hβ]
      _ = 0 := by ring
  · calc (β * x) ^ 3 + b = β ^ 3 * x ^ 3 + b := by ring
      _ = 1 * x ^ 3 + b := by rw [h3]
      _ = x ^ 3 + b := by ring
  · calc (β ^ 2 * x) ^ 3 + b = (β ^ 3) ^ 2 * x ^ 3 + b := by ring
      _ = 1 ^ 2 * x ^ 3 + b := by rw [h3]
      _ = x ^ 3 + b := by ring
