import Mathlib.Tactic

namespace ECDLP.R276J0

/-- Vieta relations for the three 2-torsion x-coordinates `{r, omega*r, omega^2*r}` on `y^2 = x^3 + b`:
    their sum and pairwise-product sum vanish, and their product equals `-b`. -/
theorem j0_2torsion_vieta {R : Type*} [CommRing R]
    (r b omega : R)
    (hr : r ^ 3 = -b)
    (hw : omega ^ 2 + omega + 1 = 0) :
    (r + omega * r + omega ^ 2 * r = 0) ∧
    (r * (omega * r) + (omega * r) * (omega ^ 2 * r) + (omega ^ 2 * r) * r = 0) ∧
    (r * (omega * r) * (omega ^ 2 * r) = -b) := by
  have hw3 : omega ^ 3 = 1 := by linear_combination (omega - 1) * hw
  refine ⟨?_, ?_, ?_⟩
  · linear_combination r * hw
  · linear_combination r ^ 2 * omega * hw
  · linear_combination hr + r ^ 3 * hw3

end ECDLP.R276J0
