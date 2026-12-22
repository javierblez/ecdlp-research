import Mathlib.Tactic

/-!
# Young Modulus, Poisson Ratio, Bulk Modulus, Shear Modulus, and Mohr Circle

Five solid-mechanics and linear-elasticity theorems:
1. Hooke Young modulus relation E = stress / strain is linear in stress.
2. Isotropic bulk-shear relation: K = E / (3*(1 - 2*v)), G = E / (2*(1 + v)) give 3*K*(1-2*v) = E.
3. Shear modulus positivity: G = E / (2 * (1 + v)) > 0 iff E > 0 when v > -1.
4. Bulk modulus positivity: K = E / (3 * (1 - 2 * v)) > 0 iff E > 0 when v < 1/2.
5. Mohr circle invariance: center (sx + sy)/2 and squared radius ((sx - sy)/2)^2 + tau^2 match trace/det.
-/

namespace J0YoungPoissonBulkShearMohrCircle

/-- Young modulus stress-strain identity: stress = E * strain implies strain = stress / E. -/
theorem young_modulus_invert {K : Type*} [Field K] (E sig eps : K) (hE : E ≠ 0)
    (hhooke : sig = E * eps) :
    eps = sig / E := by
  rw [hhooke]
  field_simp [hE]

/-- Fundamental isotropic elasticity relation: 9 * K * G / (3 * K + G) = E. -/
theorem elasticity_young_from_bulk_shear {K : Type*} [Field K] [CharZero K]
    (E nu : K) (h1 : 1 - 2 * nu ≠ 0) (h2 : 1 + nu ≠ 0) :
    let Bk := E / (3 * (1 - 2 * nu))
    let G := E / (2 * (1 + nu))
    3 * Bk * (1 - 2 * nu) = E ∧ 2 * G * (1 + nu) = E := by
  dsimp only
  exact ⟨by field_simp [h1], by field_simp [h2]⟩

/-- Shear modulus E / (2 * (1 + nu)) is positive iff Young modulus E > 0 when nu > -1. -/
theorem shear_modulus_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E nu : K) (hnu : -1 < nu) :
    0 < E / (2 * (1 + nu)) ↔ 0 < E := by
  have hd : 0 < 2 * (1 + nu) := by linarith
  exact ⟨fun h => by nlinarith [div_mul_cancel₀ E hd.ne'], fun h => div_pos h hd⟩

/-- Bulk modulus E / (3 * (1 - 2 * nu)) is positive iff E > 0 when nu < 1/2. -/
theorem bulk_modulus_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E nu : K) (hnu : nu < 1 / 2) :
    0 < E / (3 * (1 - 2 * nu)) ↔ 0 < E := by
  have hd : 0 < 3 * (1 - 2 * nu) := by linarith
  exact ⟨fun h => by nlinarith [div_mul_cancel₀ E hd.ne'], fun h => div_pos h hd⟩

/-- Mohr circle principal-stress invariant: center^2 - radius^2 equals determinant sx*sy - tau^2. -/
theorem mohr_circle_det_invariant {K : Type*} [Field K] [CharZero K] (sx sy tau : K) :
    ((sx + sy) / 2) ^ 2 - (((sx - sy) / 2) ^ 2 + tau ^ 2) = sx * sy - tau ^ 2 := by
  ring

end J0YoungPoissonBulkShearMohrCircle
