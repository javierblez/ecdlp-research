import Mathlib.Tactic.Ring

namespace R202_j0_3

/-- Karatsuba 2-limb product decomposition for 128-bit limb multiplication of
    256-bit secp256k1 field elements over any CommRing. -/
theorem karatsuba_two_limb {R : Type*} [CommRing R] (a0 a1 b0 b1 S : R) :
    (a1 * S + a0) * (b1 * S + b0) =
    a1 * b1 * S ^ 2 + ((a1 + a0) * (b1 + b0) - a1 * b1 - a0 * b0) * S + a0 * b0 := by
  ring

end R202_j0_3
