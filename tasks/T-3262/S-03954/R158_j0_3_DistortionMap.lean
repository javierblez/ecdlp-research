import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R158_j0.3: Supersingular F_{p^2} Distortion-Map Curve Invariance
Over any commutative ring `R`, if `ω^2 + ω + 1 = 0`, then `ω^3 = 1` and
`(ω * x)^3 + b = x^3 + b`.
-/

theorem supersingular_distortion_map {R : Type*} [CommRing R] (ω x b : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (ω ^ 3 = 1) ∧ ((ω * x) ^ 3 + b = x ^ 3 + b) := by
  have h3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = 1 + (ω - 1) * (ω ^ 2 + ω + 1) := by ring
      _ = 1 + (ω - 1) * 0 := by rw [hω]
      _ = 1 := by ring
  refine ⟨h3, ?_⟩
  calc (ω * x) ^ 3 + b = ω ^ 3 * x ^ 3 + b := by ring
    _ = 1 * x ^ 3 + b := by rw [h3]
    _ = x ^ 3 + b := by ring
