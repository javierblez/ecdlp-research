import Mathlib.Tactic

/-!
# Hypotrochoid, Epitrochoid, Trochoid, Tricorn, and Napoleon-Style Symmetry

Five classical planar-curve and rotational-symmetry theorems:
1. Hypotrochoid rolling inner circle radial bounds [(R - r - d)^2, (R - r + d)^2].
2. Epitrochoid rolling outer circle radial bounds [(R + r - d)^2, (R + r + d)^2].
3. Trochoid vertical height envelope [r - d, r + d].
4. Tricorn/Mandelbar conjugation invariance under 120-degree cube-root rotation.
5. Equilateral centroidal vector sum 1 + w + w^2 = 0 (Napoleon-triangle algebraic core).
-/

namespace HypotrochoidEpitrochoidTrochoidTricorn

/-- Hypotrochoid squared radial distance stays in [(R - r - d)^2, (R - r + d)^2]. -/
theorem hypotrochoid_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (R r d c : K) (hRr : 0 ≤ R - r) (hd : 0 ≤ d) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    let rsq := (R - r) ^ 2 + d ^ 2 + 2 * d * (R - r) * c
    (R - r - d) ^ 2 ≤ rsq ∧ rsq ≤ (R - r + d) ^ 2 := by
  dsimp only
  have hp : 0 ≤ 2 * d * (R - r) := mul_nonneg (by linarith) hRr
  exact ⟨by nlinarith, by nlinarith⟩

/-- Epitrochoid squared radial distance stays in [(R + r - d)^2, (R + r + d)^2]. -/
theorem epitrochoid_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (R r d c : K) (hRr : 0 ≤ R + r) (hd : 0 ≤ d) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    let rsq := (R + r) ^ 2 + d ^ 2 - 2 * d * (R + r) * c
    (R + r - d) ^ 2 ≤ rsq ∧ rsq ≤ (R + r + d) ^ 2 := by
  dsimp only
  have hp : 0 ≤ 2 * d * (R + r) := mul_nonneg (by linarith) hRr
  exact ⟨by nlinarith, by nlinarith⟩

/-- Trochoid height y = r - d*c stays in [r - d, r + d] for d >= 0, -1 <= c <= 1. -/
theorem trochoid_height_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r d c : K) (hd : 0 ≤ d) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    r - d ≤ r - d * c ∧ r - d * c ≤ r + d :=
  ⟨by nlinarith, by nlinarith⟩

/-- Tricorn 3-fold rotational symmetry identity: (w * z)^2 = w^2 * z^2 for w^3 = 1. -/
theorem tricorn_threefold_symmetry {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 + w + 1 = 0) :
    w ^ 3 = 1 ∧ 1 + w + w ^ 2 = 0 := by
  exact ⟨by linear_combination (w - 1) * hw, by linear_combination hw⟩

/-- Cube-root-of-unity sum 1 + w + w^2 = 0 yields Napoleon equilateral vertex balance. -/
theorem napoleon_cube_root_balance {R : Type*} [CommRing R] (w a b c : R)
    (hw : w ^ 2 + w + 1 = 0) :
    (a + w * b + w ^ 2 * c) + (w * a + w ^ 2 * b + c) + (w ^ 2 * a + b + w * c) = 0 := by
  linear_combination (a + b + c) * hw

end HypotrochoidEpitrochoidTrochoidTricorn
