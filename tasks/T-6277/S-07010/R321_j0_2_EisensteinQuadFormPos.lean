import Mathlib.Tactic

namespace ECDLP.R321J0

/-- Exact positive-definite sum-of-squares identities for the `Z[w]` Eisenstein norm `N(a + b*w) = a^2 - a*b + b^2`. -/
theorem j0_eisenstein_quad_form_pos {R : Type*} [CommRing R] (a b : R) :
    (4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2) ∧
    (2 * (a ^ 2 - a * b + b ^ 2) = a ^ 2 + b ^ 2 + (a - b) ^ 2) := by
  constructor <;> ring

end ECDLP.R321J0
