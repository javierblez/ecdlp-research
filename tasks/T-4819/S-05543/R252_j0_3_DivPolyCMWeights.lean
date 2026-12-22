import Mathlib.Tactic

namespace ECDLP.R252J0

/-- CM `[omega]` equivariance weights of j=0 division polynomials `psi_3` (weight 1)
    and `psi_4 / (4*y)` (weight 0, invariant) under `omega^3 = 1`. -/
theorem j0_divpoly_cm_weights {R : Type*} [CommRing R]
    (x b omega : R)
    (hw3 : omega ^ 3 = 1) :
    (3 * (omega * x) * ((omega * x) ^ 3 + 4 * b) = omega * (3 * x * (x ^ 3 + 4 * b))) ∧
    ((omega * x) ^ 6 + 20 * b * (omega * x) ^ 3 - 8 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) := by
  refine ⟨?_, ?_⟩
  · linear_combination 3 * omega * x ^ 4 * hw3
  · linear_combination (x ^ 6 * (omega ^ 3 + 1) + 20 * b * x ^ 3) * hw3

end ECDLP.R252J0
