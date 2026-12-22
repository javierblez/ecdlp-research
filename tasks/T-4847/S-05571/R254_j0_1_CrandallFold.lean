import Mathlib.Tactic

namespace ECDLP.R254J0

/-- Single-fold Crandall / pseudo-Mersenne reduction congruence (secp256k1 `p = 2^256 - c`):
    if `p = B - c` and `x = x_lo + B * x_hi`, then `x - (x_lo + c * x_hi) = x_hi * p`. -/
theorem crandall_single_fold {R : Type*} [CommRing R]
    (x x_lo x_hi B c p : R)
    (hp : p = B - c)
    (hx : x = x_lo + B * x_hi) :
    x - (x_lo + c * x_hi) = x_hi * p := by
  linear_combination hx - x_hi * hp

end ECDLP.R254J0
