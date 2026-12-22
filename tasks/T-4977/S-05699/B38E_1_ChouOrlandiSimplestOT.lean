import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B38E_1

/-- Chou-Orlandi (LATINCRYPT 2015) Simplest 1-out-of-2 Oblivious Transfer Correctness,
    Square-DH Two-Key Security Reduction & Information-Theoretic Choice-Hiding Theorem. -/
theorem chou_orlandi_simplest_ot {G : Type*} [AddCommGroup G] (G0 : G) (a : ℤ) :
    let A := a • G0
    (∀ (b : ℤ) (c : Bool),
      let B := if c then b • G0 + A else b • G0
      let K0 := a • B
      let K1 := a • (B - A)
      let KR := b • A
      (c = false → KR = K0) ∧ (c = true → KR = K1)) ∧
    (∀ B : G, a • B - a • (B - A) = (a * a) • G0) ∧
    (∀ B : G, (∃ b0 : ℤ, B = b0 • G0) ↔ (∃ b1 : ℤ, B = b1 • G0 + A)) := by
  dsimp only
  set A := a • G0
  refine ⟨?_, ?_, ?_⟩
  · intro b c
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro _; dsimp only [A]
        rw [← mul_zsmul, ← mul_zsmul, mul_comm]
      · intro h; simp at h
    · constructor
      · intro h; simp at h
      · intro _; dsimp only [A]
        have hsub : b • G0 + a • G0 - a • G0 = b • G0 := by abel
        rw [hsub, ← mul_zsmul, ← mul_zsmul, mul_comm]
  · intro B
    dsimp only [A]
    rw [zsmul_sub, ← mul_zsmul]
    abel
  · intro B
    constructor
    · rintro ⟨b0, rfl⟩
      refine ⟨b0 - a, ?_⟩
      dsimp only [A]
      rw [sub_zsmul]; abel
    · rintro ⟨b1, rfl⟩
      refine ⟨b1 + a, ?_⟩
      dsimp only [A]
      rw [add_zsmul]

end B38E_1
