import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B22E_1

def montPoly {F : Type*} [Field F] (A x : F) : F := x ^ 3 + A * x ^ 2 + x

/-- Bernstein-Hamburg-Krasnova-Lange (CCS 2013) Elligator 2 Algebraic Theorem over ANY `Field F`:
    for Montgomery curve `y^2 = x^3 + A*x^2 + x` (`A ≠ 0`) with non-square `u ≠ 0` and `1 + u*r^2 ≠ 0`,
    defining `x1 = -A / (1 + u*r^2)` and `x2 = -A - x1`:
    1. `x2 = (u * r^2) * x1`.
    2. `f(x1) = x1 * (1 - x1 * x2)` and `f(x2) = x2 * (1 - x1 * x2)`.
    3. **Elligator 2 Ratio Identity**: `f(x2) = (u * r^2) * f(x1)` (so if `u` is a non-square and
       `r ≠ 0`, `f(x1)` and `f(x2)` lie in opposite square classes — guaranteeing a valid curve point!).
    4. **Exact Inverse Map**: `-(x1 + A) / (u * x1) = r^2` AND `-x2 / (u * (x2 + A)) = r^2`! -/
theorem elligator2_montgomery_laws {F : Type*} [Field F] (A u r : F)
    (hA : A ≠ 0) (hu : u ≠ 0) (hden : 1 + u * r ^ 2 ≠ 0) :
    let x1 := -A / (1 + u * r ^ 2)
    let x2 := -A - x1
    (x2 = u * r ^ 2 * x1) ∧
    (montPoly A x1 = x1 * (1 - x1 * x2) ∧ montPoly A x2 = x2 * (1 - x1 * x2)) ∧
    (montPoly A x2 = u * r ^ 2 * montPoly A x1) ∧
    (-(x1 + A) / (u * x1) = r ^ 2 ∧ -x2 / (u * (x2 + A)) = r ^ 2) := by
  dsimp only
  set x1 := -A / (1 + u * r ^ 2)
  set x2 := -A - x1
  have hx1_ne : x1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA) hden
  have hx2 : x2 = u * r ^ 2 * x1 := by
    dsimp only [x1, x2]; field_simp; ring
  have hf1 : montPoly A x1 = x1 * (1 - x1 * x2) := by
    unfold montPoly; dsimp only [x1, x2]; field_simp; ring
  have hf2 : montPoly A x2 = x2 * (1 - x1 * x2) := by
    unfold montPoly; dsimp only [x1, x2]; field_simp; ring
  have hratio : montPoly A x2 = u * r ^ 2 * montPoly A x1 := by
    rw [hf2, hf1]
    calc x2 * (1 - x1 * x2) = (u * r ^ 2 * x1) * (1 - x1 * x2) := by rw [hx2]
      _ = u * r ^ 2 * (x1 * (1 - x1 * x2)) := by ring
  have hx2A : x2 + A = -x1 := by dsimp only [x2]; ring
  have hx2A_ne : x2 + A ≠ 0 := by rw [hx2A]; exact neg_ne_zero.mpr hx1_ne
  refine ⟨hx2, ⟨hf1, hf2⟩, hratio, ?_, ?_⟩
  · have hnum : -(x1 + A) = x2 := by dsimp only [x2]; ring
    rw [hnum, hx2]; field_simp
  · rw [hx2A, hx2]; field_simp

end B22E_1
