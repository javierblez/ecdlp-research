import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B29A_2

/-- Classical CM Volcano `2`-Isogeny Descent `j = 1728 (D = -4) → j = 287496 (D = -16, ℤ[2i])` &
    Ascending Dual Back to `j = 1728` over ANY `Field F`. -/
theorem j1728_cm_volcano_2isog_j287496 {F : Type*} [Field F] (c x y X Y : F)
    (hon : y ^ 2 = x ^ 3 - c ^ 2 * x) (hd1 : x - c ≠ 0)
    (hon' : Y ^ 2 = X ^ 3 - 11 * c ^ 2 * X - 14 * c ^ 3) (hd2 : X + 2 * c ≠ 0) :
    let A' := -11 * c ^ 2
    let B' := -14 * c ^ 3
    let X1 := x + 2 * c ^ 2 / (x - c)
    let Y1 := y * (1 - 2 * c ^ 2 / (x - c) ^ 2)
    let X2 := X + c ^ 2 / (X + 2 * c)
    let Y2 := Y * (1 - c ^ 2 / (X + 2 * c) ^ 2)
    (4 * A' ^ 3 + 27 * B' ^ 2 = -32 * c ^ 6) ∧
    (1728 * 4 * A' ^ 3 = 287496 * (4 * A' ^ 3 + 27 * B' ^ 2)) ∧
    (Y1 ^ 2 = X1 ^ 3 + A' * X1 + B') ∧
    ((-2 * c) ^ 3 + A' * (-2 * c) + B' = 0) ∧
    (Y2 ^ 2 = X2 ^ 3 - 16 * c ^ 2 * X2) := by
  dsimp only
  refine ⟨by ring, by ring, ?_, by ring, ?_⟩
  · set d := x - c
    have hx : x = d + c := by dsimp only [d]; ring
    field_simp [hd1]
    rw [hon, hx]; ring
  · set d := X + 2 * c
    have hX : X = d - 2 * c := by dsimp only [d]; ring
    field_simp [hd2]
    rw [hon', hX]; ring

end B29A_2
