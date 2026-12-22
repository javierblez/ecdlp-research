import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B36H_1

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let s := (3 * P.1 ^ 2) / (2 * P.2)
  let x3 := s ^ 2 - 2 * P.1
  (x3, s * (P.1 - x3) - P.2)

/-- `j = 0` CM-Equivariant Sylow Torsion Tower `E[2] ⊂ E[4] ⊂ E[12] = E[4] ⊕ E[3]` & Exact Affine
    4-Torsion Doubling Criterion `j0Dbl (x, y) = (-c^2, 0) ↔ x^2 + 2*c^2*x - 2*c^4 = 0`. -/
theorem j0_e2_e4_e12_tower_and_affine_4torsion
    {G F : Type*} [AddCommGroup G] [Field F] (φ : G →+ G) (h2 : (2 : F) ≠ 0) :
    (∀ P : G, (12 : ℤ) • P = 0 →
      let P4 := (-3 : ℤ) • P
      let P3 := (4 : ℤ) • P
      P = P4 + P3 ∧ (4 : ℤ) • P4 = 0 ∧ (3 : ℤ) • P3 = 0 ∧
      (2 : ℤ) • ((2 : ℤ) • P4) = 0 ∧ φ P4 = (-3 : ℤ) • φ P ∧ φ P3 = (4 : ℤ) • φ P) ∧
    (∀ Q : G, (4 : ℤ) • Q = 0 → (3 : ℤ) • Q = 0 → Q = 0) ∧
    (∀ Q : G, (2 : ℤ) • Q = 0 → (3 : ℤ) • Q = Q) ∧
    (∀ c x y : F, y ^ 2 = x ^ 3 + c ^ 6 → y ≠ 0 →
      (j0Dbl (x, y) = (-c ^ 2, 0) ↔ x ^ 2 + 2 * c ^ 2 * x - 2 * c ^ 4 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    dsimp only
    have h4 : (4 : ℤ) • ((-3 : ℤ) • P) = 0 := by
      calc (4 : ℤ) • ((-3 : ℤ) • P) = (-1 : ℤ) • ((12 : ℤ) • P) := by rw [← mul_zsmul, ← mul_zsmul]; rfl
        _ = 0 := by rw [hP, zsmul_zero]
    refine ⟨?_, h4, ?_, ?_, map_zsmul φ (-3) P, map_zsmul φ 4 P⟩
    · calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((-3 : ℤ) + (4 : ℤ)) • P := rfl
        _ = (-3 : ℤ) • P + (4 : ℤ) • P := add_zsmul P (-3) 4
    · calc (3 : ℤ) • ((4 : ℤ) • P) = (12 : ℤ) • P := by rw [← mul_zsmul]; rfl
        _ = 0 := hP
    · calc (2 : ℤ) • ((2 : ℤ) • ((-3 : ℤ) • P)) = (4 : ℤ) • ((-3 : ℤ) • P) := by rw [← mul_zsmul]; rfl
        _ = 0 := h4
  · intro Q h4 h3
    calc Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      _ = ((4 : ℤ) + (-3 : ℤ)) • Q := rfl
      _ = (4 : ℤ) • Q + (-1 : ℤ) • ((3 : ℤ) • Q) := by rw [add_zsmul, ← mul_zsmul]; rfl
      _ = 0 := by rw [h4, h3, zsmul_zero, add_zero]
  · intro Q h2Q
    calc (3 : ℤ) • Q = ((2 : ℤ) + (1 : ℤ)) • Q := rfl
      _ = (2 : ℤ) • Q + (1 : ℤ) • Q := add_zsmul Q 2 1
      _ = Q := by rw [h2Q, zero_add, one_zsmul]
  · intro c x y hon hy
    unfold j0Dbl; dsimp only
    have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by
      have : (4 : F) = 2 ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 h2) (pow_ne_zero 2 hy)
    have h8y3 : 8 * y ^ 3 ≠ 0 := mul_ne_zero (by
      have : (8 : F) = 2 ^ 3 := by ring
      rw [this]; exact pow_ne_zero 3 h2) (pow_ne_zero 3 hy)
    constructor
    · intro hpair
      have hx3 := congrArg Prod.fst hpair
      have hnum : (x ^ 2 + 2 * c ^ 2 * x - 2 * c ^ 4) ^ 2 = 0 := by
        have h1 : (3 * x ^ 2) ^ 2 - 2 * x * (2 * y) ^ 2 = -c ^ 2 * (2 * y) ^ 2 := by
          have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
          field_simp [h2y] at hx3
          calc (3 * x ^ 2) ^ 2 - 2 * x * (2 * y) ^ 2 = x * (3 ^ 2 * x ^ 3 - 2 ^ 3 * y ^ 2) := by ring
            _ = -(2 ^ 2 * y ^ 2 * c ^ 2) := hx3
            _ = -c ^ 2 * (2 * y) ^ 2 := by ring
        calc (x ^ 2 + 2 * c ^ 2 * x - 2 * c ^ 4) ^ 2
            = x ^ 4 + 4 * c ^ 2 * x ^ 3 - 8 * c ^ 6 * x + 4 * c ^ 8 := by ring
          _ = ((3 * x ^ 2) ^ 2 - 2 * x * (4 * (x ^ 3 + c ^ 6))) - (-c ^ 2) * (4 * (x ^ 3 + c ^ 6)) := by ring
          _ = ((3 * x ^ 2) ^ 2 - 2 * x * (2 * y) ^ 2) - (-c ^ 2) * (2 * y) ^ 2 := by
                have h4 : 4 * (x ^ 3 + c ^ 6) = (2 * y) ^ 2 := by rw [← hon]; ring
                rw [h4]
          _ = 0 := by rw [h1, sub_self]
      by_contra hne; exact pow_ne_zero 2 hne hnum
    · intro hquad
      have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
      apply Prod.ext
      · rw [← sub_eq_zero]; field_simp [h2y]; rw [mul_zero]
        calc _ = (3 * x ^ 2) ^ 2 - 2 * x * (4 * y ^ 2) + c ^ 2 * (4 * y ^ 2) := by ring
          _ = (3 * x ^ 2) ^ 2 - 2 * x * (4 * (x ^ 3 + c ^ 6)) + c ^ 2 * (4 * (x ^ 3 + c ^ 6)) := by rw [hon]
          _ = (x ^ 2 + 2 * c ^ 2 * x - 2 * c ^ 4) ^ 2 := by ring
          _ = 0 := by rw [hquad]; ring
      · field_simp [h2y]; rw [mul_zero]
        calc _ = 3 * x ^ 2 * (x * (4 * y ^ 2) - (9 * x ^ 4 - 8 * x * y ^ 2)) - 8 * y ^ 2 * y ^ 2 := by ring
          _ = 3 * x ^ 2 * (x * (4 * (x ^ 3 + c ^ 6)) - (9 * x ^ 4 - 8 * x * (x ^ 3 + c ^ 6))) -
              8 * (x ^ 3 + c ^ 6) * (x ^ 3 + c ^ 6) := by rw [hon]
          _ = (x ^ 2 + 2 * c ^ 2 * x - 2 * c ^ 4) *
                (x ^ 4 - 2 * c ^ 2 * x ^ 3 + 6 * c ^ 4 * x ^ 2 + 4 * c ^ 6 * x + 4 * c ^ 8) := by ring
          _ = 0 := by rw [hquad]; ring

end B36H_1
