import Mathlib.Tactic

namespace ECDLP.R310J0

/-- Frobenius eigenvalues `1` (on `G_1`) and `p` (on `G_2`) both annihilate `X^2 - t*X + p` mod `r`. -/
theorem j0_frob_eigen_charpoly {R : Type*} [CommRing R]
    (p t q r : R) (hord : p + 1 - t = q * r) :
    (1 ^ 2 - t * 1 + p = q * r) ∧ (p ^ 2 - t * p + p = (p * q) * r) := by
  constructor
  · linear_combination hord
  · linear_combination p * hord

end ECDLP.R310J0
