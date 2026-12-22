import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B34H_2

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let s := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := s ^ 2 - P.1 - Q.1
  (x3, s * (P.1 - x3) - P.2)

/-- `j = 0` CM-Equivariant Sylow Direct-Sum Decomposition `E[6] = E[2] ⊕ E[3]` & Explicit Affine
    Realization `(-c^2, 0) + (0, -c^3) = (2*c^2, 3*c^3)` on `y^2 = x^3 + c^6`. -/
theorem j0_sylow_e6_decomposition_and_affine_sum
    {G F : Type*} [AddCommGroup G] [Field F] (φ : G →+ G) (c : F) (hc : c ≠ 0) :
    (∀ P : G, (6 : ℤ) • P = 0 →
      let P2 := (3 : ℤ) • P
      let P3 := (-2 : ℤ) • P
      P = P2 + P3 ∧ (2 : ℤ) • P2 = 0 ∧ (3 : ℤ) • P3 = 0 ∧
      φ P2 = (3 : ℤ) • φ P ∧ φ P3 = (-2 : ℤ) • φ P) ∧
    (∀ Q : G, (2 : ℤ) • Q = 0 → (3 : ℤ) • Q = 0 → Q = 0) ∧
    ((0 : F) ^ 2 = (-c ^ 2) ^ 3 + c ^ 6 ∧
     (-c ^ 3) ^ 2 = (0 : F) ^ 3 + c ^ 6 ∧
     (3 * c ^ 3) ^ 2 = (2 * c ^ 2) ^ 3 + c ^ 6 ∧
     j0Add (-c ^ 2, 0) (0, -c ^ 3) = (2 * c ^ 2, 3 * c ^ 3)) := by
  refine ⟨?_, ?_, by ring, by ring, by ring, ?_⟩
  · intro P hP
    dsimp only
    refine ⟨?_, ?_, ?_, map_zsmul φ 3 P, map_zsmul φ (-2) P⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((3 : ℤ) + (-2 : ℤ)) • P := rfl
        _ = (3 : ℤ) • P + (-2 : ℤ) • P := add_zsmul P 3 (-2)
    · calc (2 : ℤ) • ((3 : ℤ) • P) = (6 : ℤ) • P := by rw [← mul_zsmul]; rfl
        _ = 0 := hP
    · calc (3 : ℤ) • ((-2 : ℤ) • P) = (-1 : ℤ) • ((6 : ℤ) • P) := by rw [← mul_zsmul, ← mul_zsmul]; rfl
        _ = 0 := by rw [hP, zsmul_zero]
  · intro Q h2 h3
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((3 : ℤ) + (-2 : ℤ)) • Q := rfl
      _ = (3 : ℤ) • Q + (-1 : ℤ) • ((2 : ℤ) • Q) := by rw [add_zsmul, ← mul_zsmul]; rfl
      _ = 0 := by rw [h3, h2, zsmul_zero, add_zero]
  · unfold j0Add; dsimp only
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hslope : (-c ^ 3 - 0) / (0 - -c ^ 2) = -c := by field_simp [hc2]; ring
    rw [hslope]
    apply Prod.ext <;> ring

end B34H_2
