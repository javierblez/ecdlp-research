import Mathlib.Tactic.Ring

namespace R209_j0_1

/-- Exact factorization of the 3-division polynomial psi_3(x) = 3*x^4 + 12*b*x
    on a j=0 elliptic curve y^2 = x^3 + b over any CommRing. -/
theorem divpoly3_j0_factor {R : Type*} [CommRing R] (b x : R) :
    3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

end R209_j0_1
