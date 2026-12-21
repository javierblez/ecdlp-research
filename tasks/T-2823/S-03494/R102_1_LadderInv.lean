import Mathlib

namespace R102_1_LadderInv

/-- Exact Montgomery ladder difference invariant preservation in any `AddCommGroup`:
if `R1 - R0 = P`, then both the `bit = 0` transition `(2•R0, R0+R1)` and the `bit = 1`
transition `(R0+R1, 2•R1)` preserve the difference `P`. -/
theorem montgomery_ladder_diff_invariant {G : Type*} [AddCommGroup G] (P R0 R1 : G)
    (hinv : R1 - R0 = P) :
    (R0 + R1) - (2 : ℤ) • R0 = P ∧ (2 : ℤ) • R1 - (R0 + R1) = P := by
  have h20 : (2 : ℤ) • R0 = R0 + R0 := by rw [two_zsmul]
  have h21 : (2 : ℤ) • R1 = R1 + R1 := by rw [two_zsmul]
  constructor
  · rw [h20, ← hinv]; abel
  · rw [h21, ← hinv]; abel

end R102_1_LadderInv
