import Mathlib.Tactic

namespace ECDLP.R270J0

/-- CM `[omega]` equivariance of j=0 point tripling under `omega^3 = 1`:
    the tripling numerator `(x^3 + 4*b)^3 - 108*b*x^6` is strictly invariant under `x |-> omega*x`,
    while the denominator `9*x^2*(x^3 + 4*b)^2` scales by `omega^2`, giving `x(3*[omega]P) = omega * x(3*P)`. -/
theorem j0_tripling_cm_equiv {R : Type*} [CommRing R]
    (x b omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((((omega * x) ^ 3 + 4 * b) ^ 3 - 108 * b * (omega * x) ^ 6) =
      (x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6) ∧
    (omega * (9 * (omega * x) ^ 2 * ((omega * x) ^ 3 + 4 * b) ^ 2) =
      9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2) := by
  have hw6 : omega ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hw3, one_pow]
  have hwx3 : (omega * x) ^ 3 = x ^ 3 := by linear_combination x ^ 3 * hw3
  have hwx6 : (omega * x) ^ 6 = x ^ 6 := by linear_combination x ^ 6 * hw6
  refine ⟨?_, ?_⟩
  · rw [hwx3, hwx6]
  · rw [hwx3]
    linear_combination 9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 * hw3

end ECDLP.R270J0
