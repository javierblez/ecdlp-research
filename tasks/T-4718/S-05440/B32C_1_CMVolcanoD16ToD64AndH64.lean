import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B32C_1

/-- Level-2 `j = 1728` CM Volcano `2`-Isogeny Descent `D = -16 (j = 287496) → D = -64 (h = 2)`
    & Degree-2 Hilbert Class Polynomial `H_{-64}(X)` Theorem over ANY `Field F` (`s^2 = 2`). -/
theorem cm_volcano_d16_to_d64_and_h64 {F : Type*} [Field F] (s c x y : F)
    (hs : s ^ 2 = 2) (hon : y ^ 2 = x ^ 3 - 11 * c ^ 2 * x + 14 * c ^ 3)
    (hd : x - (-1 + 2 * s) * c ≠ 0) :
    let A1 := -11 * c ^ 2
    let B1 := 14 * c ^ 3
    let X0 := (-1 + 2 * s) * c
    let t1 := (16 - 12 * s) * c ^ 2
    let A2 := (-91 + 60 * s) * c ^ 2
    let B2 := (462 - 308 * s) * c ^ 3
    let j64 := (41113158120 : F) - 29071392966 * s
    let X2 := x + t1 / (x - X0)
    let Y2 := y * (1 - t1 / (x - X0) ^ 2)
    (X0 ^ 3 + A1 * X0 + B1 = 0) ∧
    (3 * X0 ^ 2 + A1 = t1 ∧ A1 - 5 * t1 = A2 ∧ B1 - 7 * X0 * t1 = B2) ∧
    (1728 * 4 * A2 ^ 3 = j64 * (4 * A2 ^ 3 + 27 * B2 ^ 2)) ∧
    (j64 ^ 2 - 82226316240 * j64 - 7367066619912 = 0) ∧
    (Y2 ^ 2 = X2 ^ 3 + A2 * X2 + B2) := by
  intro A1 B1 X0 t1 A2 B2 j64 X2 Y2
  have hs3 : s ^ 3 = 2 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 2 * s := by rw [hs]
  have hs4 : s ^ 4 = 4 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 2 ^ 2 := by rw [hs]
    _ = 4 := by ring
  have h2t : X0 ^ 3 + A1 * X0 + B1 = 0 := by
    dsimp only [X0, A1, B1]; ring_nf; simp only [hs, hs3]; ring
  have ht1 : 3 * X0 ^ 2 + A1 = t1 := by
    dsimp only [X0, A1, t1]; ring_nf; simp only [hs]; ring
  have hA2 : A1 - 5 * t1 = A2 := by dsimp only [A1, t1, A2]; ring
  have hB2 : B1 - 7 * X0 * t1 = B2 := by
    dsimp only [B1, X0, t1, B2]; ring_nf; simp only [hs]; ring
  refine ⟨h2t, ⟨ht1, hA2, hB2⟩, ?_, ?_, ?_⟩
  · dsimp only [A2, B2, j64]; ring_nf; simp only [hs, hs3, hs4]; ring
  · dsimp only [j64]; ring_nf; simp only [hs]; ring
  · have hB1 : B1 = -(X0 ^ 3 + A1 * X0) := by
      calc B1 = (X0 ^ 3 + A1 * X0 + B1) - (X0 ^ 3 + A1 * X0) := by ring
        _ = 0 - (X0 ^ 3 + A1 * X0) := by rw [h2t]
        _ = -(X0 ^ 3 + A1 * X0) := by ring
    have hon' : y ^ 2 = x ^ 3 + A1 * x + B1 := by dsimp only [A1, B1]; rw [hon]; ring
    have hd' : x - X0 ≠ 0 := hd
    dsimp only [X2, Y2]
    field_simp [hd']
    rw [hon', ← hA2, ← hB2, ← ht1, hB1]; ring

end B32C_1
