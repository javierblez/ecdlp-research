import Mathlib.Tactic

namespace ECDLP.R275J0

/-- CM `[omega]` equivariance of the j=0 3-division polynomial under `omega^3 = 1`:
    `psi_3(omega * x) = omega * psi_3(x)`, proving `E[3]` is `[omega]`-invariant. -/
theorem j0_psi3_cm_equiv {R : Type*} [CommRing R]
    (x b omega : R)
    (hw3 : omega ^ 3 = 1) :
    3 * (omega * x) * ((omega * x) ^ 3 + 4 * b) = omega * (3 * x * (x ^ 3 + 4 * b)) := by
  linear_combination 3 * omega * x ^ 4 * hw3

end ECDLP.R275J0
