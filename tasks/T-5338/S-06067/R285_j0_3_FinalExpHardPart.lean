import Mathlib.Tactic

namespace ECDLP.R285J0

/-- Pairing final-exponentiation easy-part factorization `p^12 - 1 = (p^6 - 1)*(p^2 + 1)*(p^4 - p^2 + 1)`. -/
theorem j0_final_exp_easy_factor {R : Type*} [CommRing R]
    (p : R) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  ring

end ECDLP.R285J0
