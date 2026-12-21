import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R201_j0_3

/-- Conjugate norm identity in the Eisenstein ring Z[w] (w^2 + w + 1 = 0):
    (a + b*w) * (a + b*w^2) = a^2 - a*b + b^2 over any CommRing. -/
theorem eisenstein_conj_norm {R : Type*} [CommRing R] (a b w : R)
    (hw : w ^ 2 + w + 1 = 0) :
    (a + b * w) * (a + b * w ^ 2) = a ^ 2 - a * b + b ^ 2 := by
  linear_combination (a * b + b ^ 2 * w - b ^ 2) * hw

end R201_j0_3
