import Mathlib.Tactic.Ring

namespace R197_j0_1

/-- Karatsuba cross-term identity for the constant coefficient of multiplication
    in the cubic tower Fp6 = Fp2[v]/(v^3 - xi) used in BN254 and BLS12-381. -/
theorem fp6_karatsuba_c0 {R : Type*} [CommRing R] (xi a0 a1 a2 b0 b1 b2 : R) :
    a0 * b0 + xi * (a1 * b2 + a2 * b1) =
    a0 * b0 + xi * ((a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2) := by
  ring

end R197_j0_1
