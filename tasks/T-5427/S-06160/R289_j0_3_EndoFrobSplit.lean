import Mathlib.Tactic

namespace ECDLP.R289J0

/-- Frobenius norm splitting in `End(E) = Z[omega]`:
    from `4*p = t^2 + 3*y^2` and `psi^2 = -3`, `(t + y*psi)*(t - y*psi) = 4*p`. -/
theorem j0_endo_frob_split {R : Type*} [CommRing R]
    (p t y psi : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2)
    (hpsi : psi ^ 2 = -3) :
    (t + y * psi) * (t - y * psi) = 4 * p := by
  linear_combination -hcm - y ^ 2 * hpsi

end ECDLP.R289J0
