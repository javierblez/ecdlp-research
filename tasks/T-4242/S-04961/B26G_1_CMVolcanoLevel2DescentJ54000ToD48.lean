import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B26G_1

/-- Classical Level-2 CM 2-Isogeny Volcano Descent `j = 54000 (D = -12) → D = -48` over ANY
    `Field F` containing `s` with `s^2 = 3`:
    from the non-returning 2-torsion point `X_0 = c*(-1 + 2*s)` on `E'_c : Y^2 = X^3 - 15*c^2*X + 22*c^3`,
    Vélu's 2-isogeny maps `E'_c` onto `E''_c : Y^2 = X^3 + c^2*(-135 + 60*s)*X + c^3*(694 - 420*s)`. -/
theorem cm_volcano_level2_descent_j54000_to_d48 {F : Type*} [Field F] (s c X Y : F)
    (hs : s ^ 2 = 3)
    (hon : Y ^ 2 = X ^ 3 - 15 * c ^ 2 * X + 22 * c ^ 3)
    (hd : X - c * (-1 + 2 * s) ≠ 0) :
    let X0 := c * (-1 + 2 * s)
    let t := c ^ 2 * (24 - 12 * s)
    let A2 := c ^ 2 * (-135 + 60 * s)
    let B2 := c ^ 3 * (694 - 420 * s)
    let X2 := X + t / (X - X0)
    let Y2 := Y * (1 - t / (X - X0) ^ 2)
    (X ^ 3 - 15 * c ^ 2 * X + 22 * c ^ 3 = (X - 2 * c) * (X - X0) * (X - c * (-1 - 2 * s))) ∧
    (3 * X0 ^ 2 - 15 * c ^ 2 = t ∧ -15 * c ^ 2 - 5 * t = A2 ∧ 22 * c ^ 3 - 7 * X0 * t = B2) ∧
    (4 * A2 ^ 3 + 27 * B2 ^ 2 = c ^ 6 * (-44928 - 25920 * s)) ∧
    (Y2 ^ 2 = X2 ^ 3 + A2 * X2 + B2) := by
  dsimp only
  have hs3 : s ^ 3 = 3 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 3 * s := by rw [hs]
  have hs4 : s ^ 4 = 9 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 3 ^ 2 := by rw [hs]
    _ = 9 := by ring
  have hs5 : s ^ 5 = 9 * s := by calc s ^ 5 = s ^ 4 * s := by ring
    _ = 9 * s := by rw [hs4]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ring_nf; simp only [hs]; ring
  · ring_nf; simp only [hs]; ring
  · ring
  · ring_nf; simp only [hs]; ring
  · ring_nf; simp only [hs, hs3]; ring
  · set X0 := c * (-1 + 2 * s)
    set d := X - X0
    have hX : X = d + X0 := by dsimp only [d]; ring
    field_simp [hd]
    rw [hon, hX]
    dsimp only [X0]
    ring_nf; simp only [hs, hs3, hs4, hs5]; ring

end B26G_1
