import Mathlib.Tactic.Ring

namespace R197_j0_2

/-- Cubic norm cofactor expansion in Fp6 = Fp2[v]/(v^3 - xi):
    N(a0 + a1*v + a2*v^2) = a0^3 + xi*a1^3 + xi^2*a2^3 - 3*xi*a0*a1*a2
    equals the cofactor dot-product used in Fp6 inversion. -/
theorem fp6_cubic_norm_cofactor {R : Type*} [CommRing R] (xi a0 a1 a2 : R) :
    a0 ^ 3 + xi * a1 ^ 3 + xi ^ 2 * a2 ^ 3 - 3 * xi * a0 * a1 * a2 =
    a0 * (a0 ^ 2 - xi * a1 * a2) +
    xi * a1 * (a1 ^ 2 - a0 * a2) +
    xi * a2 * (xi * a2 ^ 2 - a0 * a1) := by
  ring

end R197_j0_2
