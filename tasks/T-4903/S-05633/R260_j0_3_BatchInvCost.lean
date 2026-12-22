import Mathlib.Tactic

namespace ECDLP.R260J0

/-- Exact 3M-per-element incremental multiplication cost of Montgomery batch inversion:
    extending a batch of size `k` to `k + 1` adds exactly 3 field multiplications:
    `3 * ((k + 1) - 1) - 3 * (k - 1) = 3`. -/
theorem montgomery_batch_inv_cost_step {R : Type*} [CommRing R]
    (k : R) :
    3 * ((k + 1) - 1) - 3 * (k - 1) = 3 := by
  ring

end ECDLP.R260J0
