import Mathlib.Tactic

namespace ECDLP.R288J0

/-- CM `[omega]` equivariance of the j=0 x-only doubling map under `omega^3 = 1`:
    numerator scales by `omega` while denominator `4*(x^3 + b)` is strictly invariant. -/
theorem j0_xonly_ladder_cm {R : Type*} [CommRing R]
    (x b omega : R)
    (hw3 : omega ^ 3 = 1) :
    ((omega * x) ^ 4 - 8 * b * (omega * x) = omega * (x ^ 4 - 8 * b * x)) ∧
    (4 * ((omega * x) ^ 3 + b) = 4 * (x ^ 3 + b)) := by
  refine ⟨?_, ?_⟩
  · linear_combination omega * x ^ 4 * hw3
  · linear_combination 4 * x ^ 3 * hw3

end ECDLP.R288J0
