import Mathlib.Tactic

namespace ECDLP.R275

/-- Two-point KZG multi-opening quotient identity over vanishing polynomial `(x - z1)*(x - z2)`. -/
theorem kzg_two_point_quot {R : Type*} [CommRing R]
    (a0 a1 a2 a3 x z1 z2 : R) :
    (z2 - z1) * ((a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3) - (a0 + a1 * z1 + a2 * z1 ^ 2 + a3 * z1 ^ 3)) -
      (x - z1) * ((a0 + a1 * z2 + a2 * z2 ^ 2 + a3 * z2 ^ 3) - (a0 + a1 * z1 + a2 * z1 ^ 2 + a3 * z1 ^ 3)) =
      (z2 - z1) * (x - z1) * (x - z2) * (a2 + a3 * (x + z1 + z2)) := by
  ring

end ECDLP.R275
