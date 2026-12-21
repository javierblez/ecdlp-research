import Mathlib.Tactic.Ring

namespace R210_j0_2

/-- Sextic twist discriminant scaling on j=0 curves:
    -432 * (b * u^6)^2 = u^12 * (-432 * b^2) over any CommRing. -/
theorem j0_discriminant_twist {R : Type*} [CommRing R] (b u : R) :
    (-432 : R) * (b * u ^ 6) ^ 2 = u ^ 12 * (-432 * b ^ 2) := by
  ring

end R210_j0_2
