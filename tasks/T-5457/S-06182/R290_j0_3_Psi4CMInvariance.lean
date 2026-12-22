import Mathlib.Tactic

namespace ECDLP.R290J0

/-- CM `[omega]` stability of j=0 4-torsion `psi_4` and `phi_2` under `omega^3 = 1`. -/
theorem j0_psi4_cm_stable {R : Type*} [CommRing R]
    (x b omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((omega * x) ^ 6 + 20 * b * (omega * x) ^ 3 - 8 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) ∧
    ((omega * x) ^ 4 - 8 * b * (omega * x) = omega * (x ^ 4 - 8 * b * x)) := by
  have hw6 : omega ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hw3, one_pow]
  refine ⟨?_, ?_⟩
  · linear_combination x ^ 6 * hw6 + 20 * b * x ^ 3 * hw3
  · linear_combination omega * x ^ 4 * hw3

end ECDLP.R290J0
