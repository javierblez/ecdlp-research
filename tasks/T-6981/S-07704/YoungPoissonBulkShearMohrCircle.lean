import Mathlib.Tactic

/-!
# Young Modulus, Poisson Ratio, Bulk Modulus, Shear Modulus, and Mohr Circle

Five solid-mechanics and linear-elasticity theorems:
1. Young modulus Hooke inversion.
2. Isotropic bulk-shear-Young identities.
3. Shear modulus positivity iff.
4. Bulk modulus positivity iff.
5. Mohr circle determinant invariant.
-/

namespace YoungPoissonBulkShearMohrCircle

theorem young_invert {K : Type*} [Field K] (E sig eps : K) (hE : E ≠ 0)
    (hhooke : sig = E * eps) : eps = sig / E := by
  rw [hhooke]; field_simp [hE]

theorem bulk_shear_id {K : Type*} [Field K] [CharZero K]
    (E nu : K) (h1 : 1 - 2 * nu ≠ 0) (h2 : 1 + nu ≠ 0) :
    3 * (E / (3 * (1 - 2 * nu))) * (1 - 2 * nu) = E ∧
      2 * (E / (2 * (1 + nu))) * (1 + nu) = E :=
  ⟨by field_simp [h1], by field_simp [h2]⟩

theorem shear_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E nu : K) (hnu : -1 < nu) : 0 < E / (2 * (1 + nu)) ↔ 0 < E := by
  have hd : 0 < 2 * (1 + nu) := by linarith
  exact ⟨fun h => by nlinarith [div_mul_cancel₀ E hd.ne'], fun h => div_pos h hd⟩

theorem bulk_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E nu : K) (hnu : nu < 1 / 2) : 0 < E / (3 * (1 - 2 * nu)) ↔ 0 < E := by
  have hd : 0 < 3 * (1 - 2 * nu) := by linarith
  exact ⟨fun h => by nlinarith [div_mul_cancel₀ E hd.ne'], fun h => div_pos h hd⟩

theorem mohr_det_inv {K : Type*} [Field K] [CharZero K] (sx sy tau : K) :
    ((sx + sy) / 2) ^ 2 - (((sx - sy) / 2) ^ 2 + tau ^ 2) = sx * sy - tau ^ 2 := by
  ring

end YoungPoissonBulkShearMohrCircle
