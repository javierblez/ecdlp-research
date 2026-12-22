import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B44A_1

def jacAddNum {R : Type*} [CommRing R] (k s1 c1 d1 s2 c2 d2 : R) : R × R × R × R :=
  (s1 * c2 * d2 + s2 * c1 * d1,
   c1 * c2 - s1 * d1 * s2 * d2,
   d1 * d2 - k * s1 * c1 * s2 * c2,
   1 - k * s1 ^ 2 * s2 ^ 2)

/-- Chudnovsky-Chudnovsky (1986) / Liardet-Smart (2001) Jacobi Intersections Unified Addition:
    Exact `CommRing` Quadric Factorizations, Commutativity, Neutral Element & Inverse Law. -/
theorem jacobi_intersections_unified_addition_syzygy {R : Type*} [CommRing R]
    (k s1 c1 d1 s2 c2 d2 : R) :
    let (S3, C3, D3, W) := jacAddNum k s1 c1 d1 s2 c2 d2
    let E1 := s1 ^ 2 + c1 ^ 2 - 1
    let F1 := k * s1 ^ 2 + d1 ^ 2 - 1
    let E2 := s2 ^ 2 + c2 ^ 2 - 1
    let F2 := k * s2 ^ 2 + d2 ^ 2 - 1
    (S3 ^ 2 + C3 ^ 2 = (W + E1 + s1 ^ 2 * F2) * (W + E2 + s2 ^ 2 * F1)) ∧
    (k * S3 ^ 2 + D3 ^ 2 = (W + F1 + k * s1 ^ 2 * E2) * (W + F2 + k * s2 ^ 2 * E1)) ∧
    (jacAddNum k s1 c1 d1 s2 c2 d2 = jacAddNum k s2 c2 d2 s1 c1 d1) ∧
    (jacAddNum k 0 1 1 s2 c2 d2 = (s2, c2, d2, 1)) ∧
    (E1 = 0 → F1 = 0 → jacAddNum k (-s1) c1 d1 s1 c1 d1 = (0, 1 - k * s1 ^ 4, 1 - k * s1 ^ 4, 1 - k * s1 ^ 4)) := by
  unfold jacAddNum; dsimp only
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · intro hE hF
    have hc : c1 ^ 2 = 1 - s1 ^ 2 := by
      calc c1 ^ 2 = (s1 ^ 2 + c1 ^ 2 - 1) + (1 - s1 ^ 2) := by ring
        _ = 1 - s1 ^ 2 := by rw [hE]; ring
    have hd : d1 ^ 2 = 1 - k * s1 ^ 2 := by
      calc d1 ^ 2 = (k * s1 ^ 2 + d1 ^ 2 - 1) + (1 - k * s1 ^ 2) := by ring
        _ = 1 - k * s1 ^ 2 := by rw [hF]; ring
    apply Prod.ext
    · ring
    · apply Prod.ext
      · calc c1 * c1 - -s1 * d1 * s1 * d1 = c1 ^ 2 + s1 ^ 2 * d1 ^ 2 := by ring
          _ = (1 - s1 ^ 2) + s1 ^ 2 * (1 - k * s1 ^ 2) := by rw [hc, hd]
          _ = 1 - k * s1 ^ 4 := by ring
      · apply Prod.ext
        · calc d1 * d1 - k * -s1 * c1 * s1 * c1 = d1 ^ 2 + k * s1 ^ 2 * c1 ^ 2 := by ring
            _ = (1 - k * s1 ^ 2) + k * s1 ^ 2 * (1 - s1 ^ 2) := by rw [hd, hc]
            _ = 1 - k * s1 ^ 4 := by ring
        · ring

/-- Exact Affine Closure of Jacobi Intersections Unified Addition over ANY `Field F`. -/
theorem jacobi_intersections_affine_closure {F : Type*} [Field F]
    (k s1 c1 d1 s2 c2 d2 : F)
    (hE1 : s1 ^ 2 + c1 ^ 2 = 1) (hF1 : k * s1 ^ 2 + d1 ^ 2 = 1)
    (hE2 : s2 ^ 2 + c2 ^ 2 = 1) (hF2 : k * s2 ^ 2 + d2 ^ 2 = 1)
    (hW : 1 - k * s1 ^ 2 * s2 ^ 2 ≠ 0) :
    let (S3, C3, D3, W) := jacAddNum k s1 c1 d1 s2 c2 d2
    (S3 / W) ^ 2 + (C3 / W) ^ 2 = 1 ∧ k * (S3 / W) ^ 2 + (D3 / W) ^ 2 = 1 := by
  have hsyz := jacobi_intersections_unified_addition_syzygy k s1 c1 d1 s2 c2 d2
  dsimp only at hsyz ⊢
  have h1 : s1 ^ 2 + c1 ^ 2 - 1 = 0 := sub_eq_zero.mpr hE1
  have h2 : k * s1 ^ 2 + d1 ^ 2 - 1 = 0 := sub_eq_zero.mpr hF1
  have h3 : s2 ^ 2 + c2 ^ 2 - 1 = 0 := sub_eq_zero.mpr hE2
  have h4 : k * s2 ^ 2 + d2 ^ 2 - 1 = 0 := sub_eq_zero.mpr hF2
  rcases hsyz with ⟨hS, hD, _, _, _⟩
  rw [h1, h2, h3, h4] at hS hD
  unfold jacAddNum at hS hD ⊢; dsimp only at hS hD ⊢
  have hW2 : (1 - k * s1 ^ 2 * s2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hW
  constructor
  · rw [div_pow, div_pow, ← add_div, hS, div_eq_iff hW2]; ring
  · rw [div_pow, div_pow, mul_div_assoc', ← add_div, hD, div_eq_iff hW2]; ring

end B44A_1
