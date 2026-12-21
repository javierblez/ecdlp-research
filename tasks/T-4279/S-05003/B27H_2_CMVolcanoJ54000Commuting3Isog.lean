import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B27H_2

/-- Classical CM Volcano Commuting `3`-Isogeny on `j = 54000` (`D = -12`, `E'_c : Y^2 = X^3 - 15*c^2*X + 22*c^3`)
    over ANY `Field F`:
    from the 3-torsion abscissa `X_0 = 3*c`, Vélu's 3-isogeny maps `E'_c` onto its exact `(-3)`-scaling
    `Y^2 = X^3 - 135*c^2*X - 594*c^3` (preserving `j = 54000` and completing the `(2, 3)`-isogeny square)! -/
theorem cm_volcano_j54000_commuting_3isog {F : Type*} [Field F] (c X Y : F)
    (hon : Y ^ 2 = X ^ 3 - 15 * c ^ 2 * X + 22 * c ^ 3)
    (hd : X - 3 * c ≠ 0) :
    let X0 := 3 * c
    let A1 := -15 * c ^ 2
    let B1 := 22 * c ^ 3
    let t := 24 * c ^ 2
    let u := 16 * c ^ 3
    let A3 := -135 * c ^ 2
    let B3 := -594 * c ^ 3
    let X' := X + t / (X - X0) + u / (X - X0) ^ 2
    let Y' := Y * (1 - t / (X - X0) ^ 2 - 2 * u / (X - X0) ^ 3)
    (3 * X0 ^ 4 + 6 * A1 * X0 ^ 2 + 12 * B1 * X0 - A1 ^ 2 = 0) ∧
    (X0 ^ 3 + A1 * X0 + B1 = 4 * c ^ 3) ∧
    (A1 - 5 * t = A3 ∧ B1 - 7 * (u + X0 * t) = B3 ∧
     1728 * 4 * A3 ^ 3 = 54000 * (4 * A3 ^ 3 + 27 * B3 ^ 2)) ∧
    (Y' ^ 2 = X' ^ 3 + A3 * X' + B3) := by
  dsimp only
  refine ⟨by ring, by ring, ⟨by ring, by ring, by ring⟩, ?_⟩
  set d := X - 3 * c
  have hX : X = d + 3 * c := by dsimp only [d]; ring
  field_simp [hd]
  rw [hon, hX]
  ring

end B27H_2
