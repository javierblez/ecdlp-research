import Mathlib

namespace T0001_R124_2

/-- Shamir 2-of-n Lagrange interpolation identity over any `CommRing R`:
eliminating `a1` between `y1 = a0 + a1 * x1` and `y2 = a0 + a1 * x2` recovers `(x2 - x1) * a0`. -/
theorem shamir_2of2_lagrange {R : Type*} [CommRing R] (a0 a1 x1 x2 : R) :
    x2 * (a0 + a1 * x1) - x1 * (a0 + a1 * x2) = (x2 - x1) * a0 := by
  ring

/-- Additive share-refreshing invariance (proactive secret sharing):
adding a zero-constant polynomial `b1 * x` preserves `a0` while refreshing shares `y_i ↦ y_i + b1 * x_i`. -/
theorem shamir_proactive_refresh {R : Type*} [CommRing R] (a0 a1 b1 x1 x2 : R) :
    x2 * (a0 + (a1 + b1) * x1) - x1 * (a0 + (a1 + b1) * x2) = (x2 - x1) * a0 := by
  ring

end T0001_R124_2
