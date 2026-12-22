import Mathlib.Tactic

namespace ECDLP.R297

/-- Montgomery ladder scalar state transitions `(R0, R1) = (k • P, (k + 1) • P) -> (2k, 2k+1, 2k+2)`. -/
theorem mont_ladder_transitions {G : Type*} [AddCommGroup G]
    (P R0 R1 : G) (k : ℤ)
    (h0 : R0 = k • P) (h1 : R1 = (k + 1) • P) :
    ((2 : ℤ) • R0 = (2 * k) • P) ∧
    (R0 + R1 = (2 * k + 1) • P) ∧
    ((2 : ℤ) • R1 = (2 * k + 2) • P) := by
  subst h0 h1
  refine ⟨by rw [← mul_zsmul], ?_, ?_⟩
  · rw [← add_zsmul]; congr 1; ring
  · rw [← mul_zsmul]; congr 1; ring

end ECDLP.R297
