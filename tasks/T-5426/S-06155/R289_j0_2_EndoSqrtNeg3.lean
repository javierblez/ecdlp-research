import Mathlib.Tactic

namespace ECDLP.R289J0

/-- Degree-3 CM endomorphism `psi = 2*phi + 1` satisfies `psi^2 = -3` (`sqrt(-3)` in `End(E) = Z[omega]`). -/
theorem j0_endo_sqrt_neg3 {R : Type*} [CommRing R]
    (phi : R)
    (hphi : phi ^ 2 + phi + 1 = 0) :
    (2 * phi + 1) ^ 2 = -3 := by
  linear_combination 4 * hphi

end ECDLP.R289J0
