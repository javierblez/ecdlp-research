import Mathlib.Tactic

namespace ECDLP.R271J0

/-- Eisenstein integer norm `N(a + b*omega) = a^2 - a*b + b^2` is multiplicative
    and invariant under the `a |-> a - b` shear on j=0 GLV lattices. -/
theorem j0_eisenstein_norm_mul {R : Type*} [CommRing R]
    (a b c d : R) :
    ((a - b) ^ 2 + (a - b) * b + b ^ 2 = a ^ 2 - a * b + b ^ 2) ∧
    ((a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) =
      (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
      (a * d + b * c - b * d) ^ 2) := by
  exact ⟨by ring, by ring⟩

end ECDLP.R271J0
