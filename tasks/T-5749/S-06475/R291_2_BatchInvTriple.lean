import Mathlib.Tactic

namespace ECDLP.R291

/-- Montgomery 3-way batch inversion: a single inverse `inv_abc` recovers `a⁻¹`, `b⁻¹`, and `c⁻¹`. -/
theorem mont_batch_inv_triple {R : Type*} [CommRing R]
    (a b c inv_abc : R) (h : a * b * c * inv_abc = 1) :
    a * (b * c * inv_abc) = 1 ∧ b * (a * c * inv_abc) = 1 ∧ c * (a * b * inv_abc) = 1 := by
  refine ⟨by linear_combination h, by linear_combination h, by linear_combination h⟩

end ECDLP.R291
