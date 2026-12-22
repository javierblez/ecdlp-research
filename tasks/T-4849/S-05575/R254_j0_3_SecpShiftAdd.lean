import Mathlib.Tactic

namespace ECDLP.R254J0

/-- libsecp256k1 Crandall constant split `c = S + r0` (`2^32 + 977`):
    folding `x_lo + c * x_hi` decomposes into word shift plus small multiply `x_lo + S * x_hi + r0 * x_hi`. -/
theorem crandall_shift_add_split {R : Type*} [CommRing R]
    (x_lo x_hi c S r0 : R)
    (hc : c = S + r0) :
    x_lo + c * x_hi = x_lo + S * x_hi + r0 * x_hi := by
  linear_combination x_hi * hc

end ECDLP.R254J0
