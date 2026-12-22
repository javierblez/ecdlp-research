import Mathlib.Tactic

namespace ECDLP.R319J0

/-- Exact Joye-Quisquater / Sylvester projective addition formula on the `j=0` twisted Fermat cubic `U^3 + V^3 = d*W^3`. -/
theorem j0_fermat_addition {R : Type*} [CommRing R]
    (U1 V1 W1 U2 V2 W2 d : R)
    (h1 : U1 ^ 3 + V1 ^ 3 = d * W1 ^ 3)
    (h2 : U2 ^ 3 + V2 ^ 3 = d * W2 ^ 3) :
    (V1 ^ 2 * U2 * W2 - V2 ^ 2 * U1 * W1) ^ 3 +
      (U1 ^ 2 * V2 * W2 - U2 ^ 2 * V1 * W1) ^ 3 =
      d * (W1 ^ 2 * U2 * V2 - W2 ^ 2 * U1 * V1) ^ 3 := by
  linear_combination
    (W1 ^ 3 * U2 ^ 3 * V2 ^ 3 - 3 * W1 * W2 ^ 2 * U1 * V1 * U2 ^ 2 * V2 ^ 2 +
      (U1 ^ 3 * V2 ^ 3 + V1 ^ 3 * U2 ^ 3) * W2 ^ 3) * h1 +
    (3 * W1 ^ 2 * W2 * U1 ^ 2 * V1 ^ 2 * U2 * V2 - W2 ^ 3 * U1 ^ 3 * V1 ^ 3 -
      (U1 ^ 3 * V2 ^ 3 + V1 ^ 3 * U2 ^ 3) * W1 ^ 3) * h2

end ECDLP.R319J0
