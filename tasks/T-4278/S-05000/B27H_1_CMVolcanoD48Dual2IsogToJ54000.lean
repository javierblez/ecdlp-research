import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B27H_1

/-- Classical Level-2 CM Volcano Ascending Dual `2`-Isogeny `D = -48 → j = 54000 (D = -12)` over ANY
    `Field F` with `s^2 = 3`:
    from `X_0'' = c*(2 - 4*s)` on `E''_c`, Vélu's dual 2-isogeny cancels `s = √3` completely and
    lands on `Y^2 = X^3 - 240*c^2*X + 1408*c^3` (the `u = 2` scaling of `E'_c`, exact `j = 54000`)! -/
theorem cm_volcano_d48_dual_2isog_to_j54000 {F : Type*} [Field F] (s c X Y : F)
    (hs : s ^ 2 = 3)
    (hon : Y ^ 2 = X ^ 3 + c ^ 2 * (-135 + 60 * s) * X + c ^ 3 * (694 - 420 * s))
    (hd : X - c * (2 - 4 * s) ≠ 0) :
    let A2 := c ^ 2 * (-135 + 60 * s)
    let B2 := c ^ 3 * (694 - 420 * s)
    let X0d := c * (2 - 4 * s)
    let td := c ^ 2 * (21 + 12 * s)
    let A3 := -240 * c ^ 2
    let B3 := 1408 * c ^ 3
    let X3 := X + td / (X - X0d)
    let Y3 := Y * (1 - td / (X - X0d) ^ 2)
    (X0d ^ 3 + A2 * X0d + B2 = 0) ∧
    (3 * X0d ^ 2 + A2 = td ∧ A2 - 5 * td = A3 ∧ B2 - 7 * X0d * td = B3) ∧
    (1728 * 4 * A3 ^ 3 = 54000 * (4 * A3 ^ 3 + 27 * B3 ^ 2)) ∧
    (Y3 ^ 2 = X3 ^ 3 + A3 * X3 + B3) := by
  dsimp only
  have hs3 : s ^ 3 = 3 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 3 * s := by rw [hs]
  have hs4 : s ^ 4 = 9 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 3 ^ 2 := by rw [hs]
    _ = 9 := by ring
  have hs5 : s ^ 5 = 9 * s := by calc s ^ 5 = s ^ 4 * s := by ring
    _ = 9 * s := by rw [hs4]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, by ring, ?_⟩
  · ring_nf; simp only [hs, hs3]; ring
  · ring_nf; simp only [hs]; ring
  · ring
  · ring_nf; simp only [hs]; ring
  · set X0d := c * (2 - 4 * s)
    set d := X - X0d
    have hX : X = d + X0d := by dsimp only [d]; ring
    field_simp [hd]
    rw [hon, hX]
    dsimp only [X0d]
    ring_nf; simp only [hs, hs3, hs4, hs5]; ring

end B27H_1
