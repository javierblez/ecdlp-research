import Mathlib.Tactic

namespace ECDLP.R296J0

/-- Sextic-twist untwist commutes with negation and the `j = 0` CM endomorphism `beta^3 = 1`. -/
theorem j0_untwist_neg_endo {R : Type*} [CommRing R]
    (xp yp b w beta : R)
    (h1 : (yp * w ^ 3) ^ 2 = (xp * w ^ 2) ^ 3 + b)
    (hbeta : beta ^ 3 = 1) :
    ((-yp) * w ^ 3 = -(yp * w ^ 3)) ∧
    ((yp * w ^ 3) ^ 2 = (beta * xp * w ^ 2) ^ 3 + b) := by
  refine ⟨by ring, ?_⟩
  linear_combination h1 - (xp * w ^ 2) ^ 3 * hbeta

end ECDLP.R296J0
