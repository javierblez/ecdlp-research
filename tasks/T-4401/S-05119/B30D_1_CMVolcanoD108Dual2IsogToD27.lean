import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B30D_1

/-- Classical CM Volcano Ascending Dual `2`-Isogeny `D = -108 (h = 3) → D = -27 (j = -12288000)`
    over ANY `Field F` with `r^3 = 2`: cancels BOTH `2^(1/3)` and `2^(2/3)` completely! -/
theorem cm_volcano_d108_dual_2isog_to_d27 {F : Type*} [Field F] (r c X Y : F)
    (hr : r ^ 3 = 2)
    (hon : Y ^ 2 = X ^ 3 + c ^ 2 * (-720 - 480 * r - 375 * r ^ 2) * X +
        c ^ 3 * (-11132 - 8400 * r - 6720 * r ^ 2))
    (hd : X - c * (-10 * r - 8 * r ^ 2) ≠ 0) :
    let A2 := c ^ 2 * (-720 - 480 * r - 375 * r ^ 2)
    let B2 := c ^ 3 * (-11132 - 8400 * r - 6720 * r ^ 2)
    let X0d := c * (-10 * r - 8 * r ^ 2)
    let td := c ^ 2 * (240 - 96 * r - 75 * r ^ 2)
    let A3 := -1920 * c ^ 2
    let B3 := -32384 * c ^ 3
    let X3 := X + td / (X - X0d)
    let Y3 := Y * (1 - td / (X - X0d) ^ 2)
    (X0d ^ 3 + A2 * X0d + B2 = 0) ∧
    (3 * X0d ^ 2 + A2 = td ∧ A2 - 5 * td = A3 ∧ B2 - 7 * X0d * td = B3) ∧
    (1728 * 4 * A3 ^ 3 = (-12288000) * (4 * A3 ^ 3 + 27 * B3 ^ 2)) ∧
    (Y3 ^ 2 = X3 ^ 3 + A3 * X3 + B3) := by
  intro A2 B2 X0d td A3 B3 X3 Y3
  have hr4 : r ^ 4 = 2 * r := by calc r ^ 4 = r ^ 3 * r := by ring
    _ = 2 * r := by rw [hr]
  have hr5 : r ^ 5 = 2 * r ^ 2 := by calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
    _ = 2 * r ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = 4 := by calc r ^ 6 = (r ^ 3) ^ 2 := by ring
    _ = 2 ^ 2 := by rw [hr]
    _ = 4 := by ring
  have h2t : X0d ^ 3 + A2 * X0d + B2 = 0 := by
    dsimp only [X0d, A2, B2]; ring_nf; simp only [hr, hr4, hr5, hr6]; ring
  have htd : 3 * X0d ^ 2 + A2 = td := by
    dsimp only [X0d, A2, td]; ring_nf; simp only [hr, hr4]; ring
  have hA3 : A2 - 5 * td = A3 := by dsimp only [A2, td, A3]; ring
  have hB3 : B2 - 7 * X0d * td = B3 := by
    dsimp only [B2, X0d, td, B3]; ring_nf; simp only [hr, hr4]; ring
  refine ⟨h2t, ⟨htd, hA3, hB3⟩, by dsimp only [A3, B3]; ring, ?_⟩
  have hB2 : B2 = -(X0d ^ 3 + A2 * X0d) := by
    calc B2 = (X0d ^ 3 + A2 * X0d + B2) - (X0d ^ 3 + A2 * X0d) := by ring
      _ = 0 - (X0d ^ 3 + A2 * X0d) := by rw [h2t]
      _ = -(X0d ^ 3 + A2 * X0d) := by ring
  have hon' : Y ^ 2 = X ^ 3 + A2 * X + B2 := hon
  have hd' : X - X0d ≠ 0 := hd
  dsimp only [X3, Y3]
  field_simp [hd']
  rw [hon', ← hA3, ← hB3, ← htd, hB2]
  ring

end B30D_1
