import Mathlib.Tactic

namespace ECDLP.R316J0

/-- Exact Vélu 2-isogeny curve-closure identity from `j=0` curve `y^2 = x^3 - r^3` to `Y^2 = X^3 - 15*r^2*X - 22*r^3`. -/
theorem j0_velu2_curve_closure {R : Type*} [CommRing R] (x r : R) :
    (x ^ 2 + r * x + r ^ 2) * ((x - r) ^ 2 - 3 * r ^ 2) ^ 2 =
      (x ^ 2 - r * x + 3 * r ^ 2) ^ 3 -
      15 * r ^ 2 * (x ^ 2 - r * x + 3 * r ^ 2) * (x - r) ^ 2 -
      22 * r ^ 3 * (x - r) ^ 3 := by
  ring

end ECDLP.R316J0
