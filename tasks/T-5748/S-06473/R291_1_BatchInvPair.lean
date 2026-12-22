import Mathlib.Tactic

namespace ECDLP.R291

/-- Montgomery 2-way batch inversion: a single inverse `inv_ab` recovers both `a⁻¹` and `b⁻¹`. -/
theorem mont_batch_inv_pair {R : Type*} [CommRing R]
    (a b inv_ab : R) (h : a * b * inv_ab = 1) :
    a * (b * inv_ab) = 1 ∧ b * (a * inv_ab) = 1 := by
  constructor <;> linear_combination h

end ECDLP.R291
