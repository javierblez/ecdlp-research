import Mathlib

namespace R98_1_BatchInvSound

/-- Exact two-element Montgomery trick over any `Field K`:
recovering both `a⁻¹` and `b⁻¹` from a single inversion `(a * b)⁻¹`. -/
theorem montgomery_trick_pair {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    b * (a * b)⁻¹ = a⁻¹ ∧ a * (a * b)⁻¹ = b⁻¹ := by
  constructor
  · rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  · rw [mul_inv_rev, mul_comm b⁻¹ a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- Inductive prefix-product step for `n`-element Montgomery batch inversion:
if `P ≠ 0` and `x ≠ 0`, then `P * (P * x)⁻¹ = x⁻¹` and `x * (P * x)⁻¹ = P⁻¹`. -/
theorem montgomery_batch_step {K : Type*} [Field K] (P x : K) (hP : P ≠ 0) (hx : x ≠ 0) :
    P * (P * x)⁻¹ = x⁻¹ ∧ x * (P * x)⁻¹ = P⁻¹ :=
  (montgomery_trick_pair P x hP hx).symm

end R98_1_BatchInvSound
