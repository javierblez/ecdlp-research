import Mathlib.Tactic

namespace ECDLP.R271J0

/-- Cyclotomic eigenvalue identities for j=0 CM curves:
    if `lam^2 + lam + 1 = q * n`, then `(lam + 1)^2 - (lam + 1) + 1 = q * n`
    and `lam^3 - 1 = (lam - 1) * q * n`. -/
theorem j0_lam_charpoly {R : Type*} [CommRing R]
    (lam q n : R)
    (hcyc : lam ^ 2 + lam + 1 = q * n) :
    ((lam + 1) ^ 2 - (lam + 1) + 1 = q * n) ∧
    (lam ^ 3 - 1 = (lam - 1) * q * n) := by
  refine ⟨?_, ?_⟩
  · linear_combination hcyc
  · linear_combination (lam - 1) * hcyc

end ECDLP.R271J0
