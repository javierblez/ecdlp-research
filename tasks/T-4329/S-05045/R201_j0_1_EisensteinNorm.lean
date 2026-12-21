import Mathlib.Tactic.Ring

namespace R201_j0_1

/-- Multiplicativity of the Eisenstein integer norm N(a + b*w) = a^2 - a*b + b^2
    under Z[w] multiplication (w^2 = -w - 1), used in j=0 CM Frobenius & GLV lattice analysis. -/
theorem eisenstein_norm_mul {R : Type*} [CommRing R] (a b c d : R) :
    (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
    (a * d + b * c - b * d) ^ 2 =
    (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) := by
  ring

end R201_j0_1
