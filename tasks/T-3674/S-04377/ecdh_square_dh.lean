import Mathlib

/-- Squaring a scalar is the same as applying the scalar twice. -/
theorem ecdh_square_dh {G : Type*} [AddCommGroup G] (G0 : G) (a : ℤ) :
    a • (a • G0) = (a * a) • G0 := by
  rw [← mul_smul]
