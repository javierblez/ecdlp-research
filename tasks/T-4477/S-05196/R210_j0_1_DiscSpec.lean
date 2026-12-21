import Mathlib.Tactic.Ring

namespace R210_j0_1

/-- Short Weierstrass discriminant specialization at a = 0 (j = 0 curves y^2 = x^3 + b):
    Delta = -16 * (4 * 0^3 + 27 * b^2) = -432 * b^2 over any CommRing. -/
theorem j0_discriminant_spec {R : Type*} [CommRing R] (b : R) :
    (-16 : R) * (4 * 0 ^ 3 + 27 * b ^ 2) = -432 * b ^ 2 := by
  ring

end R210_j0_1
