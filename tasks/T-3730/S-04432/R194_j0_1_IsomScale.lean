import Mathlib.Tactic.Ring

namespace R194_j0_1

/-- Weierstrass isomorphism (x, y) -> (u^2 * x, u^3 * y) maps y^2 = x^3 + b onto y'^2 = x'^3 + u^6 * b. -/
theorem j0_weierstrass_isom_scaling (b u x y : ℤ) :
    (u ^ 3 * y) ^ 2 - (u ^ 2 * x) ^ 3 - u ^ 6 * b = u ^ 6 * (y ^ 2 - x ^ 3 - b) := by
  ring

end R194_j0_1
