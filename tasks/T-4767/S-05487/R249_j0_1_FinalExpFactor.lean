import Mathlib.Tactic

namespace ECDLP.R249J0

/-- Exact factorization of the F_{p^12}^* final-exponentiation exponent `p^12 - 1`
    into the easy part `(p^6 - 1) * (p^2 + 1)` and the hard cyclotomic part `Phi_12(p) = p^4 - p^2 + 1`. -/
theorem fp12_final_exp_factor {R : Type*} [CommRing R]
    (p : R) :
    (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) = p ^ 12 - 1 := by
  ring

end ECDLP.R249J0
