import Mathlib.Tactic.Ring

namespace R191_j0_1

/-- Radix-R Karatsuba 3-multiplication identity used in 256-bit secp256k1 & 381-bit BLS12-381 arithmetic. -/
theorem karatsuba_radix_mul (R a1 a0 b1 b0 : ℤ) :
    (a1 * R + a0) * (b1 * R + b0) =
      a1 * b1 * R ^ 2 + ((a1 + a0) * (b1 + b0) - a1 * b1 - a0 * b0) * R + a0 * b0 := by
  ring

end R191_j0_1
