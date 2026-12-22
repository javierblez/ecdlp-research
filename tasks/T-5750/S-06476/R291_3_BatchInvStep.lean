import Mathlib.Tactic

namespace ECDLP.R291

/-- Montgomery N-way prefix-product inductive step: `(P * x) * inv_next = 1` yields `x⁻¹ = P * inv_next` and `P⁻¹ = x * inv_next`. -/
theorem mont_batch_inv_step {R : Type*} [CommRing R]
    (P x inv_next : R) (h : P * x * inv_next = 1) :
    x * (P * inv_next) = 1 ∧ P * (x * inv_next) = 1 := by
  constructor <;> linear_combination h

end ECDLP.R291
