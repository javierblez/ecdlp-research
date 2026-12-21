import Mathlib.Tactic.Ring

namespace R198_j0_1

/-- Algebraic decomposition of g(Z*u^2*x1) - Z^3*u^6*g(x1) for the RFC 9380
    Simplified SWU map on the isogenous curve E': y^2 = x^3 + A*x + B. -/
theorem swu_ratio_decomp {R : Type*} [CommRing R] (A B Z u x1 : R) :
    (Z * u ^ 2 * x1) ^ 3 + A * (Z * u ^ 2 * x1) + B =
    Z ^ 3 * u ^ 6 * (x1 ^ 3 + A * x1 + B) +
    (1 - Z ^ 3 * u ^ 6) * B + (Z * u ^ 2 - Z ^ 3 * u ^ 6) * A * x1 := by
  ring

end R198_j0_1
