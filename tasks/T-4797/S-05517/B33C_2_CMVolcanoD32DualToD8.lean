import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B33C_2

/-- Classical CM Volcano Ascending Dual `2`-Isogeny `D = -32 (h = 2) → D = -8 (j = 8000 = 20^3)`
    over ANY `Field F` (`s^2 = 2`): cancels `√2` completely! -/
theorem cm_volcano_d32_dual_2isog_to_d8 {F : Type*} [Field F] (s c X Y : F)
    (hs : s ^ 2 = 2)
    (hon : Y ^ 2 = X ^ 3 + (-210 + 180 * s) * c ^ 2 * X + (2072 - 1260 * s) * c ^ 3)
    (hd : X - (4 - 6 * s) * c ≠ 0) :
    let A2 := (-210 + 180 * s) * c ^ 2
    let B2 := (2072 - 1260 * s) * c ^ 3
    let X0d := (4 - 6 * s) * c
    let td := (54 + 36 * s) * c ^ 2
    let A3 := -480 * c ^ 2
    let B3 := 3584 * c ^ 3
    let X3 := X + td / (X - X0d)
    let Y3 := Y * (1 - td / (X - X0d) ^ 2)
    (X0d ^ 3 + A2 * X0d + B2 = 0) ∧
    (3 * X0d ^ 2 + A2 = td ∧ A2 - 5 * td = A3 ∧ B2 - 7 * X0d * td = B3) ∧
    (1728 * 4 * A3 ^ 3 = 8000 * (4 * A3 ^ 3 + 27 * B3 ^ 2)) ∧
    (Y3 ^ 2 = X3 ^ 3 + A3 * X3 + B3) := by
  intro A2 B2 X0d td A3 B3 X3 Y3
  have hs3 : s ^ 3 = 2 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 2 * s := by rw [hs]
  have h2t : X0d ^ 3 + A2 * X0d + B2 = 0 := by
    dsimp only [X0d, A2, B2]; ring_nf; simp only [hs, hs3]; ring
  have htd : 3 * X0d ^ 2 + A2 = td := by
    dsimp only [X0d, A2, td]; ring_nf; simp only [hs]; ring
  have hA3 : A2 - 5 * td = A3 := by dsimp only [A2, td, A3]; ring
  have hB3 : B2 - 7 * X0d * td = B3 := by
    dsimp only [B2, X0d, td, B3]; ring_nf; simp only [hs]; ring
  refine ⟨h2t, ⟨htd, hA3, hB3⟩, by dsimp only [A3, B3]; ring, ?_⟩
  have hB2 : B2 = -(X0d ^ 3 + A2 * X0d) := by
    calc B2 = (X0d ^ 3 + A2 * X0d + B2) - (X0d ^ 3 + A2 * X0d) := by ring
      _ = 0 - (X0d ^ 3 + A2 * X0d) := by rw [h2t]
      _ = -(X0d ^ 3 + A2 * X0d) := by ring
  have hon' : Y ^ 2 = X ^ 3 + A2 * X + B2 := hon
  have hd' : X - X0d ≠ 0 := hd
  dsimp only [X3, Y3]
  field_simp [hd']
  rw [hon', ← hA3, ← hB3, ← htd, hB2]; ring

end B33C_2
