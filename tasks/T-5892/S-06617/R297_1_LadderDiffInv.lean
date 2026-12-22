import Mathlib.Tactic

namespace ECDLP.R297

/-- Constant-time Montgomery ladder differential invariant `R1 - R0 = P` across both bit branches. -/
theorem mont_ladder_diff_inv {G : Type*} [AddCommGroup G] (P : G) (k : ℤ) :
    ((2 * k + 1) • P - (2 * k) • P = P) ∧
    ((2 * k + 2) • P - (2 * k + 1) • P = P) := by
  constructor
  · rw [add_zsmul, one_zsmul]; abel
  · rw [add_zsmul, add_zsmul, one_zsmul]
    have h2 : (2 : ℤ) • P = P + P := by rw [two_zsmul]
    rw [h2]; abel

end ECDLP.R297
