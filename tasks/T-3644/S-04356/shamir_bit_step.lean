import Mathlib

/-- One Shamir bit step doubles the accumulator and adds the selected bits. -/
theorem shamir_bit_step_update {G : Type*} [AddCommGroup G]
    (P Q : G) (a b r1 r2 : ℤ) :
    (2 : ℤ) • (a • P + b • Q) + (r1 • P + r2 • Q) =
      (2 * a + r1) • P + (2 * b + r2) • Q := by
  simp only [smul_add, ← mul_smul]
  module
