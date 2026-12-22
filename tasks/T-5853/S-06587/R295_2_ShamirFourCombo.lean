import Mathlib.Tactic

namespace ECDLP.R295

/-- Exact 4-entry precomputation table `{0, P, Q, P + Q}` for Shamir's Trick bit-pairs `(da, db) in {0, 1}^2`. -/
theorem shamir_four_combo {G : Type*} [AddCommGroup G] (P Q : G) :
    ((0 : ℤ) • P + (0 : ℤ) • Q = 0) ∧
    ((1 : ℤ) • P + (0 : ℤ) • Q = P) ∧
    ((0 : ℤ) • P + (1 : ℤ) • Q = Q) ∧
    ((1 : ℤ) • P + (1 : ℤ) • Q = P + Q) := by
  refine ⟨by simp, by simp, by simp, by simp⟩

end ECDLP.R295
