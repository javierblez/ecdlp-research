import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B25F_1

/-- Ascending 3-isogeny `φ̂_3 : E'_c (j = -12288000, D = -27) → E_{-2c^3} (j = 0, D = -3)`
    from kernel `x0' = -6*c` (`vQ = -24*c^2`, `uQ = -8*c^3`, scaled by `(1/9, 1/27)`). -/
def phi3Asc {F : Type*} [Field F] (c : F) (Q : F × F) : F × F :=
  let D := Q.1 + 6 * c
  ((Q.1 - 24 * c ^ 2 / D - 8 * c ^ 3 / D ^ 2) / 9,
   Q.2 * (1 + 24 * c ^ 2 / D ^ 2 + 16 * c ^ 3 / D ^ 3) / 27)

/-- Classical CM Volcano Ascending 3-Isogeny Theorem (`j = -12288000 → j = 0`) over ANY `Field F` (`2, 3 ≠ 0`):
    1. Kernel `x0' = -6*c` satisfies `ψ_3(x0') = 0` on `E'_c : Y^2 = X^3 - 120*c^2*X - 506*c^3`.
    2. For EVERY `(X, Y)` on `E'_c` with `X + 6*c ≠ 0`, `phi3Asc c (X, Y)` lies EXACTLY on
       `E_{-2c^3} : y^2 = x^3 - 2*c^3` (`j = 0`!). -/
theorem cm_volcano_ascending_3isogeny_to_j0 {F : Type*} [Field F] (c X Y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hpt : Y ^ 2 = X ^ 3 - 120 * c ^ 2 * X - 506 * c ^ 3) (hD : X + 6 * c ≠ 0) :
    let A := -120 * c ^ 2
    let B := -506 * c ^ 3
    let R := phi3Asc c (X, Y)
    (3 * (-6 * c) ^ 4 + 6 * A * (-6 * c) ^ 2 + 12 * B * (-6 * c) - A ^ 2 = 0) ∧
    (R.2 ^ 2 = R.1 ^ 3 - 2 * c ^ 3) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  unfold phi3Asc; dsimp only
  set D := X + 6 * c
  have hD' : D ≠ 0 := hD
  field_simp
  dsimp only [D]
  rw [hpt]; ring

end B25F_1
