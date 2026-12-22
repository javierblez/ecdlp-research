import Mathlib.Tactic

namespace ECDLP.R277J0

/-- CM `[omega]` equivariance of j=0 doubling numerators under `omega^3 = 1`:
    x-numerator scales by `omega`, y-numerator is strictly invariant (`2*([omega]P) = [omega](2*P)`). -/
theorem j0_double_cm_scale {R : Type*} [CommRing R]
    (x b omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((omega * x) * ((omega * x) ^ 3 - 8 * b) = omega * (x * (x ^ 3 - 8 * b))) ∧
    ((omega * x) ^ 6 + 20 * b * (omega * x) ^ 3 - 8 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) := by
  have hw6 : omega ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hw3, one_pow]
  refine ⟨?_, ?_⟩
  · linear_combination omega * x ^ 4 * hw3
  · linear_combination x ^ 6 * hw6 + 20 * b * x ^ 3 * hw3

end ECDLP.R277J0
