import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace B17B_1

def threePBLS12 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u

def rBLS12 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 4 - u ^ 2 + 1

def betaBLS12 {R : Type*} [CommRing R] (u : R) : R :=
  -(u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2)

/-- Universal `BLS12` (`j = 0`) closed-form CM cube-root polynomials over ANY `CommRing R`:
    1. `β_BLS12(u) = -(u^5 - 3u^4 + 3u^3 - u + 2)` satisfies
       `β_BLS12(u)^2 + β_BLS12(u) + 1 = (u^4 - 4u^3 + 7u^2 - 6u + 3) * (3*p_BLS12(u))`,
    2. Both `-u^2` and `u^2 - 1` satisfy `X^2 + X + 1 = r_BLS12(u)` identically. -/
theorem universal_bls12_cm_polys {R : Type*} [CommRing R] (u : R) :
    (betaBLS12 u ^ 2 + betaBLS12 u + 1 =
      (u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3) * threePBLS12 u) ∧
    ((-u ^ 2) ^ 2 + (-u ^ 2) + 1 = rBLS12 u) ∧
    ((u ^ 2 - 1) ^ 2 + (u ^ 2 - 1) + 1 = rBLS12 u) := by
  unfold betaBLS12 threePBLS12 rBLS12
  exact ⟨by ring, by ring, by ring⟩

def u381 : ℤ := -0xd201000000010000
def u377 : ℤ := 0x8508c00000000001

/-- Concrete instantiation of the universal `BLS12` CM cube-root polynomial on both
    `BLS12-381` and `BLS12-377`: `3 ∣ threePBLS12 u` and `p ∣ β(u)^2 + β(u) + 1`. -/
theorem bls12_381_377_universal_beta_cert :
    (3 : ℤ) ∣ threePBLS12 u381 ∧
    (3 : ℤ) ∣ threePBLS12 u377 ∧
    (threePBLS12 u381 / 3) ∣ (betaBLS12 u381 ^ 2 + betaBLS12 u381 + 1) ∧
    (threePBLS12 u377 / 3) ∣ (betaBLS12 u377 ^ 2 + betaBLS12 u377 + 1) := by
  have h381 : threePBLS12 u381 % 3 = 0 := by unfold threePBLS12 u381; norm_num
  have h377 : threePBLS12 u377 % 3 = 0 := by unfold threePBLS12 u377; norm_num
  have hd381 : (3 : ℤ) ∣ threePBLS12 u381 := Int.dvd_of_emod_eq_zero h381
  have hd377 : (3 : ℤ) ∣ threePBLS12 u377 := Int.dvd_of_emod_eq_zero h377
  refine ⟨hd381, hd377, ?_, ?_⟩
  · have hu := (universal_bls12_cm_polys u381).1
    have hmul : 3 * (threePBLS12 u381 / 3) = threePBLS12 u381 := Int.mul_ediv_cancel' hd381
    refine ⟨3 * (u381 ^ 4 - 4 * u381 ^ 3 + 7 * u381 ^ 2 - 6 * u381 + 3), ?_⟩
    calc betaBLS12 u381 ^ 2 + betaBLS12 u381 + 1
        = (u381 ^ 4 - 4 * u381 ^ 3 + 7 * u381 ^ 2 - 6 * u381 + 3) * threePBLS12 u381 := hu
      _ = (u381 ^ 4 - 4 * u381 ^ 3 + 7 * u381 ^ 2 - 6 * u381 + 3) * (3 * (threePBLS12 u381 / 3)) := by
          rw [hmul]
      _ = (threePBLS12 u381 / 3) * (3 * (u381 ^ 4 - 4 * u381 ^ 3 + 7 * u381 ^ 2 - 6 * u381 + 3)) := by
          ring
  · have hu := (universal_bls12_cm_polys u377).1
    have hmul : 3 * (threePBLS12 u377 / 3) = threePBLS12 u377 := Int.mul_ediv_cancel' hd377
    refine ⟨3 * (u377 ^ 4 - 4 * u377 ^ 3 + 7 * u377 ^ 2 - 6 * u377 + 3), ?_⟩
    calc betaBLS12 u377 ^ 2 + betaBLS12 u377 + 1
        = (u377 ^ 4 - 4 * u377 ^ 3 + 7 * u377 ^ 2 - 6 * u377 + 3) * threePBLS12 u377 := hu
      _ = (u377 ^ 4 - 4 * u377 ^ 3 + 7 * u377 ^ 2 - 6 * u377 + 3) * (3 * (threePBLS12 u377 / 3)) := by
          rw [hmul]
      _ = (threePBLS12 u377 / 3) * (3 * (u377 ^ 4 - 4 * u377 ^ 3 + 7 * u377 ^ 2 - 6 * u377 + 3)) := by
          ring

end B17B_1
