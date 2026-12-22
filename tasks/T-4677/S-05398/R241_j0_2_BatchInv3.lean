import Mathlib.Tactic

namespace MontBatchInv3

theorem mont_batch_inv_3 {R : Type*} [CommRing R]
    (a b c pinv : R) (h : pinv * ((a * b) * c) = 1) :
    ((a * b) * pinv) * c = 1 ∧
    (a * (c * pinv)) * b = 1 ∧
    (b * (c * pinv)) * a = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination h

end MontBatchInv3
