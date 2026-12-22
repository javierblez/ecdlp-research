import Mathlib.Tactic

namespace ECDLP.R341J0

/-- Exact `k = 12` pairing final-exponentiation cyclotomic split `p^12 - 1 = (p^6 - 1)*(p^2 + 1)*Phi_12(p)`. -/
theorem j0_finalexp_k12_factor {R : Type*} [CommRing R] (p : R) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  ring

end ECDLP.R341J0
