import Mathlib.Tactic

namespace ECDLP.R260J0

/-- 3-element Montgomery batch inversion identity:
    given `inv_abc * (a * b * c) = 1`, the 3 individual inverses are recovered via
    `inv_abc * (b * c)`, `inv_abc * (a * c)`, and `inv_abc * (a * b)`. -/
theorem montgomery_batch_inv3 {R : Type*} [CommRing R]
    (a b c inv_abc : R)
    (hinv : inv_abc * (a * b * c) = 1) :
    (a * (inv_abc * (b * c)) = 1) ∧
    (b * (inv_abc * (a * c)) = 1) ∧
    (c * (inv_abc * (a * b)) = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination hinv

end ECDLP.R260J0
