import Mathlib.Tactic

namespace ECDLP.R297J0

/-- Positive-definite quadratic form identity `4*(a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2` for the `j = 0` GLV lattice. -/
theorem j0_eis_norm_posdef {R : Type*} [CommRing R]
    (a b : R) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  ring

end ECDLP.R297J0
