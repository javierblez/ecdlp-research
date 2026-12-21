import Mathlib

namespace R102_2_LadderStep

/-- Exact Montgomery ladder scalar recurrence in any `AddCommGroup`:
from `(k•P, (k+1)•P)`, doubling and adding advance to `(2*k)•P`, `(2*k+1)•P`, and `(2*k+2)•P`. -/
theorem montgomery_ladder_scalar_step {G : Type*} [AddCommGroup G] (P : G) (k : ℤ) :
    (2 : ℤ) • (k • P) = (2 * k) • P ∧
    k • P + (k + 1) • P = (2 * k + 1) • P ∧
    (2 : ℤ) • ((k + 1) • P) = (2 * k + 2) • P := by
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_smul]
  · rw [← add_zsmul]; congr 1; ring
  · rw [smul_smul]; congr 1; ring

end R102_2_LadderStep
