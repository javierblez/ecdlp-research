import Mathlib.Tactic

namespace ECDLP.R296J0

/-- Sextic-twist untwist doubling tangent slope scaling `lam_E = lam' * w` and `x3` equivariance. -/
theorem j0_untwist_doubling {R : Type*} [CommRing R]
    (xp yp lam w : R)
    (hlam : 2 * yp * lam = 3 * xp ^ 2) :
    (2 * (yp * w ^ 3) * (lam * w) = 3 * (xp * w ^ 2) ^ 2) ∧
    ((lam * w) ^ 2 - 2 * (xp * w ^ 2) = w ^ 2 * (lam ^ 2 - 2 * xp)) := by
  refine ⟨?_, by ring⟩
  linear_combination w ^ 4 * hlam

end ECDLP.R296J0
