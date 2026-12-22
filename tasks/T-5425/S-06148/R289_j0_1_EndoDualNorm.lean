import Mathlib.Tactic

namespace ECDLP.R289J0

/-- Dual CM endomorphism `phi_hat = -1 - phi` and exact degree `deg(a + b*phi) = a^2 - a*b + b^2`
    on j=0 curves where `phi^2 + phi + 1 = 0`. -/
theorem j0_endo_dual_degree {R : Type*} [CommRing R]
    (a b phi : R)
    (hphi : phi ^ 2 + phi + 1 = 0) :
    (phi + (-1 - phi) = -1) ∧
    (phi * (-1 - phi) = 1) ∧
    ((a + b * phi) * (a + b * (-1 - phi)) = a ^ 2 - a * b + b ^ 2) := by
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination -hphi
  · linear_combination -b ^ 2 * hphi

end ECDLP.R289J0
