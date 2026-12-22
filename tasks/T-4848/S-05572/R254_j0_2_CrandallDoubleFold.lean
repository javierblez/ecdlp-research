import Mathlib.Tactic

namespace ECDLP.R254J0

/-- Two-fold pseudo-Mersenne reduction congruence:
    folding `x = x_lo + B * x_hi` to `x_lo + c * x_hi = y_lo + B * y_hi` and then to `y_lo + c * y_hi`
    satisfies `x - (y_lo + c * y_hi) = (x_hi + y_hi) * p`. -/
theorem crandall_double_fold {R : Type*} [CommRing R]
    (x x_lo x_hi y_lo y_hi B c p : R)
    (hp : p = B - c)
    (hx : x = x_lo + B * x_hi)
    (hy : x_lo + c * x_hi = y_lo + B * y_hi) :
    x - (y_lo + c * y_hi) = (x_hi + y_hi) * p := by
  linear_combination hx + hy - (x_hi + y_hi) * hp

end ECDLP.R254J0
