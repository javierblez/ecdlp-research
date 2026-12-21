import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B23H_2

/-- Exact affine doubling `[2](x, y)` on `j = 0` curve `y^2 = x^3 + b`. -/
def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Complete `j = 0` 3-Torsion Characterization & CM/Non-CM Splitting Theorem over ANY `Field F` (`2, 3 ≠ 0`):
    for ANY affine point `(x0, y0)` on `y^2 = x^3 + b` (`y0 ≠ 0`):
    1. `[2](x0, y0) = (x0, -y0) ↔ 3 * x0 * (x0^3 + 4*b) = 0` (exact 3-torsion characterization!).
    2. `3 * x0 * (x0^3 + 4*b) = 0 ↔ (x0 = 0 ∧ y0^2 = b) ∨ (x0^3 = -4*b ∧ y0^2 = -3*b)`.
    3. Non-CM `G_3` orbit closure: `β^3 = 1 ∧ x0^3 = -4*b → (β*x0)^3 = -4*b`. -/
theorem j0_complete_3torsion_splitting {F : Type*} [Field F] (b β x0 y0 : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hpt : y0 ^ 2 = x0 ^ 3 + b) (hy : y0 ≠ 0) :
    (j0Dbl (x0, y0) = (x0, -y0) ↔ 3 * x0 * (x0 ^ 3 + 4 * b) = 0) ∧
    (3 * x0 * (x0 ^ 3 + 4 * b) = 0 ↔ (x0 = 0 ∧ y0 ^ 2 = b) ∨ (x0 ^ 3 = -4 * b ∧ y0 ^ 2 = -3 * b)) ∧
    (β ^ 3 = 1 → x0 ^ 3 = -4 * b → (β * x0) ^ 3 = -4 * b) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hx3_diff : (3 * x0 ^ 2 / (2 * y0)) ^ 2 - 2 * x0 - x0 =
      -3 * x0 * (x0 ^ 3 + 4 * b) / (4 * y0 ^ 2) := by
    field_simp; rw [hpt]; ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hdbl
      unfold j0Dbl at hdbl
      have hx : (3 * x0 ^ 2 / (2 * y0)) ^ 2 - 2 * x0 = x0 := congrArg Prod.fst hdbl
      have h0 : -3 * x0 * (x0 ^ 3 + 4 * b) / (4 * y0 ^ 2) = 0 := by
        rw [← hx3_diff, hx, sub_self]
      have hnum : -3 * x0 * (x0 ^ 3 + 4 * b) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero h4 (pow_ne_zero 2 hy))
      calc 3 * x0 * (x0 ^ 3 + 4 * b) = -(-3 * x0 * (x0 ^ 3 + 4 * b)) := by ring
        _ = -0 := by rw [hnum]
        _ = 0 := neg_zero
    · intro hpsi
      have hx : (3 * x0 ^ 2 / (2 * y0)) ^ 2 - 2 * x0 = x0 := by
        apply sub_eq_zero.mp
        rw [hx3_diff]
        have hnum : -3 * x0 * (x0 ^ 3 + 4 * b) = 0 := by
          calc -3 * x0 * (x0 ^ 3 + 4 * b) = -(3 * x0 * (x0 ^ 3 + 4 * b)) := by ring
            _ = -0 := by rw [hpsi]
            _ = 0 := neg_zero
        rw [hnum, zero_div]
      unfold j0Dbl; dsimp only
      apply Prod.ext
      · exact hx
      · rw [hx, sub_self, mul_zero, zero_sub]
  · constructor
    · intro hpsi
      rcases mul_eq_zero.mp hpsi with h3x | hcub
      · have hx0 : x0 = 0 := (mul_eq_zero.mp h3x).resolve_left h3
        exact Or.inl ⟨hx0, by rw [hpt, hx0]; ring⟩
      · have hxc : x0 ^ 3 = -4 * b := by
          calc x0 ^ 3 = (x0 ^ 3 + 4 * b) - 4 * b := by ring
            _ = 0 - 4 * b := by rw [hcub]
            _ = -4 * b := by ring
        exact Or.inr ⟨hxc, by rw [hpt, hxc]; ring⟩
    · rintro (⟨hx0, _⟩ | ⟨hxc, _⟩)
      · rw [hx0]; ring
      · rw [hxc]; ring
  · intro hβ hxc
    calc (β * x0) ^ 3 = β ^ 3 * x0 ^ 3 := by ring
      _ = 1 * (-4 * b) := by rw [hβ, hxc]
      _ = -4 * b := one_mul _

end B23H_2
