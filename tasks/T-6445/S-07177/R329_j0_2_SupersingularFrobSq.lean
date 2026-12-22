import Mathlib.Tactic

namespace ECDLP.R329J0

/-- Exact supersingular `j = 0` Frobenius (`pi^2 = -p`, `t = 0`) norm identities `pi^4 = p^2` and `(pi - 1)*(pi + 1) = -(p + 1)`. -/
theorem j0_supersingular_frob_sq {R : Type*} [CommRing R]
    (pi p : R) (hpi : pi ^ 2 = -p) :
    (pi ^ 4 = p ^ 2) ∧ ((pi - 1) * (pi + 1) = -(p + 1)) := by
  constructor
  · linear_combination (pi ^ 2 - p) * hpi
  · linear_combination hpi

end ECDLP.R329J0
