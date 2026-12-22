import Mathlib.Tactic

namespace ECDLP.R308J0

/-- RFC 9380 Simplified-SWU core algebraic identity `g(t * x1) = t^3 * g(x1)` for `t = Z * u^2`. -/
theorem j0_swu_ratio_cube {R : Type*} [CommRing R]
    (A B t x1 : R)
    (h : A * (t ^ 2 + t) * x1 + B * (t ^ 2 + t + 1) = 0) :
    (t * x1) ^ 3 + A * (t * x1) + B = t ^ 3 * (x1 ^ 3 + A * x1 + B) := by
  linear_combination (1 - t) * h

end ECDLP.R308J0
