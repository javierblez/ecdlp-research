import Mathlib.Tactic

namespace ECDLP.R331J0

/-- Exact `mu_3` diagonal automorphism invariance of the Hessian cubic `X^3 + Y^3 + Z^3 = 3*d*X*Y*Z`. -/
theorem j0_hessian_mu3_invariance {R : Type*} [CommRing R] (ω X Y Z d : R) (hω : ω ^ 3 = 1) :
    (ω * X) ^ 3 + (ω ^ 2 * Y) ^ 3 + Z ^ 3 - 3 * d * (ω * X) * (ω ^ 2 * Y) * Z =
      X ^ 3 + Y ^ 3 + Z ^ 3 - 3 * d * X * Y * Z := by
  linear_combination (X ^ 3 + Y ^ 3 * (ω ^ 3 + 1) - 3 * d * X * Y * Z) * hω

end ECDLP.R331J0
