import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B24G_1

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- `j = 0` Closed-Form Affine Doubling, Exact 4-Torsion Criterion, and CM `φ`-Covariance Theorem
    over ANY `Field F` (`2 ≠ 0`):
    1. `x([2]P) = x*(x^3 - 8*b) / (4*(x^3 + b))` and `y([2]P) = (x^6 + 20*b*x^3 - 8*b^2) / (8*y^3)`.
    2. Exact 4-torsion: `y([2]P) = 0 ↔ x^6 + 20*b*x^3 - 8*b^2 = 0`.
    3. CM `φ`-covariance: `β^3 = 1 → [2](β*x, y) = (β * ([2]P).1, ([2]P).2)`. -/
theorem j0_closed_form_dbl_and_4torsion {F : Type*} [Field F] (b β x y : F)
    (h2 : (2 : F) ≠ 0) (hpt : y ^ 2 = x ^ 3 + b) (hy : y ≠ 0) (hβ : β ^ 3 = 1) :
    let D := j0Dbl (x, y)
    (D.1 = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))) ∧
    (D.2 = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3)) ∧
    (D.2 = 0 ↔ x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = 0) ∧
    (j0Dbl (β * x, y) = (β * D.1, D.2)) := by
  dsimp only
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have hxb : x ^ 3 + b ≠ 0 := by rw [← hpt]; exact pow_ne_zero 2 hy
  have hx : (j0Dbl (x, y)).1 = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) := by
    unfold j0Dbl; dsimp only; field_simp; rw [hpt]; ring
  have hy_eq : (j0Dbl (x, y)).2 = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
    unfold j0Dbl; dsimp only; field_simp
    have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
    rw [hy4, hpt]; ring
  refine ⟨hx, hy_eq, ?_, ?_⟩
  · rw [hy_eq]
    have hden : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy)
    exact div_eq_zero_iff.trans ⟨fun h => h.resolve_right hden, Or.inl⟩
  · unfold j0Dbl; dsimp only
    apply Prod.ext
    · field_simp; rw [hβ]; ring
    · field_simp; rw [hβ]; ring

end B24G_1
