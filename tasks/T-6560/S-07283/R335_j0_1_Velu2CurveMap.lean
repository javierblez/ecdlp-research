import Mathlib.Tactic

namespace ECDLP.R335J0

/-- Exact algebraic curve-map identity for the Velu 2-isogeny from `j = 0` (`y^2 = x^3 - r^3`) to `j = 54000` (`Y^2 = X^3 - 15*r^2*X - 22*r^3`). -/
theorem j0_velu2_curve_map {R : Type*} [CommRing R] (x r : R) :
    (x - r) * ((x * (x - r) + 3 * r ^ 2) ^ 3 - 15 * r ^ 2 * (x * (x - r) + 3 * r ^ 2) * (x - r) ^ 2 -
      22 * r ^ 3 * (x - r) ^ 3) = (x ^ 3 - r ^ 3) * ((x - r) ^ 2 - 3 * r ^ 2) ^ 2 := by
  ring

end ECDLP.R335J0
