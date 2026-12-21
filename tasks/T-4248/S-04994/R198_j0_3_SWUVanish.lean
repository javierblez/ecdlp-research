import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R198_j0_3

/-- Under the RFC 9380 Simplified SWU choice (Z^2*u^4 + Z*u^2)*(A*x1) = -B*(Z^2*u^4 + Z*u^2 + 1),
    the remainder term in g(Z*u^2*x1) - Z^3*u^6*g(x1) vanishes identically over any CommRing. -/
theorem swu_remainder_vanishes {R : Type*} [CommRing R] (A B Z u x1 : R)
    (hx1 : (Z ^ 2 * u ^ 4 + Z * u ^ 2) * (A * x1) = -B * (Z ^ 2 * u ^ 4 + Z * u ^ 2 + 1)) :
    (Z ^ 2 * u ^ 4 + Z * u ^ 2) *
      ((1 - Z ^ 3 * u ^ 6) * B + (Z * u ^ 2 - Z ^ 3 * u ^ 6) * A * x1) = 0 := by
  linear_combination (Z * u ^ 2 - Z ^ 3 * u ^ 6) * hx1

end R198_j0_3
