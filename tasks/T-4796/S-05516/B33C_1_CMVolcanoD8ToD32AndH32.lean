import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B33C_1

/-- Classical CM Volcano `2`-Isogeny Descent `D = -8 (j = 8000) → D = -32 (h = 2)` & Degree-2
    Hilbert Class Polynomial `H_{-32}(X) = X^2 - 52250000*X + 2300^3` Theorem over ANY `Field F`
    (`s^2 = 2`). -/
theorem cm_volcano_d8_to_d32_and_h32 {F : Type*} [Field F] (s c x y : F)
    (hs : s ^ 2 = 2) (hon : y ^ 2 = x ^ 3 - 30 * c ^ 2 * x + 56 * c ^ 3)
    (hd : x - (-2 + 3 * s) * c ≠ 0) :
    let A1 := -30 * c ^ 2
    let B1 := 56 * c ^ 3
    let X0 := (-2 + 3 * s) * c
    let t1 := (36 - 36 * s) * c ^ 2
    let A2 := (-210 + 180 * s) * c ^ 2
    let B2 := (2072 - 1260 * s) * c ^ 3
    let j32 := (26125000 : F) - 18473000 * s
    let X2 := x + t1 / (x - X0)
    let Y2 := y * (1 - t1 / (x - X0) ^ 2)
    (X0 ^ 3 + A1 * X0 + B1 = 0) ∧
    (3 * X0 ^ 2 + A1 = t1 ∧ A1 - 5 * t1 = A2 ∧ B1 - 7 * X0 * t1 = B2) ∧
    (1728 * 4 * A2 ^ 3 = j32 * (4 * A2 ^ 3 + 27 * B2 ^ 2)) ∧
    (j32 ^ 2 - 52250000 * j32 + 2300 ^ 3 = 0) ∧
    (Y2 ^ 2 = X2 ^ 3 + A2 * X2 + B2) := by
  intro A1 B1 X0 t1 A2 B2 j32 X2 Y2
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
  · dsimp only [A2, B2, j32]; ring_nf; simp only [hs, hs3, hs4]; ring
  · dsimp only [j32]; ring_nf; simp only [hs]; ring
  · have hB1 : B1 = -(X0 ^ 3 + A1 * X0) := by
      calc B1 = (X0 ^ 3 + A1 * X0 + B1) - (X0 ^ 3 + A1 * X0) := by ring
        _ = 0 - (X0 ^ 3 + A1 * X0) := by rw [h2t]
        _ = -(X0 ^ 3 + A1 * X0) := by ring
    have hon' : y ^ 2 = x ^ 3 + A1 * x + B1 := by dsimp only [A1, B1]; rw [hon]; ring
    have hd' : x - X0 ≠ 0 := hd
    dsimp only [X2, Y2]
    field_simp [hd']
    rw [hon', ← hA2, ← hB2, ← ht1, hB1]; ring

end B33C_1
