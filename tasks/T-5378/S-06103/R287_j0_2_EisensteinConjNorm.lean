import Mathlib.Tactic

namespace ECDLP.R287J0

/-- Exact Eisenstein trace `alpha + alpha_bar = 2*a - b` and norm `alpha * alpha_bar = a^2 - a*b + b^2`
    for `alpha = a + b*omega` when `omega^2 + omega + 1 = 0`. -/
theorem j0_eisenstein_trace_norm {R : Type*} [CommRing R]
    (a b omega : R)
    (hw : omega ^ 2 + omega + 1 = 0) :
    ((a + b * omega) + (a + b * omega ^ 2) = 2 * a - b) ∧
    ((a + b * omega) * (a + b * omega ^ 2) = a ^ 2 - a * b + b ^ 2) := by
  have hw3 : omega ^ 3 = 1 := by linear_combination (omega - 1) * hw
  refine ⟨?_, ?_⟩
  · linear_combination b * hw
  · linear_combination a * b * hw + b ^ 2 * hw3

end ECDLP.R287J0
