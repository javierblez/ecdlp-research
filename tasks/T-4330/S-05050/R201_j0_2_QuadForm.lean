import Mathlib.Tactic.Ring

namespace R201_j0_2

/-- Positive-definite quadratic form identity for the Eisenstein integer norm:
    4 * (a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2 over any CommRing. -/
theorem eisenstein_norm_quad_form {R : Type*} [CommRing R] (a b : R) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  ring

end R201_j0_2
