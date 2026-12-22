import Mathlib.Tactic

namespace ECDLP.R245J0

/-- Dual 3-isogeny rescaling isomorphism from `Y'^2 = X'^3 + 729*b` back to `y2^2 = x2^3 + b`:
    substituting `X' = 9 * x2` and `Y' = 27 * y2` factors out `729 = 9^3 = 27^2`. -/
theorem velu3_dual_rescale_iso {R : Type*} [CommRing R]
    (x2 y2 b : R) :
    (27 * y2) ^ 2 - ((9 * x2) ^ 3 + 729 * b) = 729 * (y2 ^ 2 - (x2 ^ 3 + b)) := by
  ring

end ECDLP.R245J0
