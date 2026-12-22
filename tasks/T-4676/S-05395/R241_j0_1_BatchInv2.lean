import Mathlib.Tactic

namespace MontBatchInv2

theorem mont_batch_inv_2 {R : Type*} [CommRing R]
    (a b pinv : R) (h : pinv * (a * b) = 1) :
    (b * pinv) * a = 1 ∧ (a * pinv) * b = 1 := by
  constructor <;> linear_combination h

end MontBatchInv2
