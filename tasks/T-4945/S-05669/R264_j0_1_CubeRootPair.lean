import Mathlib.Tactic

namespace ECDLP.R264J0

/-- Symmetric sum-product identities for the Shallue-van de Woestijne / Fouque-Tibouchi
    pair `x1 + x2 = -1` with `z = x1 - x2`:
    `4 * (x1 * x2) = 1 - z^2` and `4 * (x1^3 + x2^3) = -1 - 3 * z^2`. -/
theorem svdw_pair_sum_prod {R : Type*} [CommRing R]
    (x1 x2 z : R)
    (hsum : x1 + x2 = -1)
    (hz : z = x1 - x2) :
    (4 * (x1 * x2) = 1 - z ^ 2) ∧ (4 * (x1 ^ 3 + x2 ^ 3) = -1 - 3 * z ^ 2) := by
  have hx2 : x2 = -1 - x1 := by linear_combination hsum
  rw [hz, hx2]
  refine ⟨by ring, by ring⟩

end ECDLP.R264J0
