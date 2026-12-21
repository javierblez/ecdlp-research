import Mathlib.Tactic.Linarith

namespace R177_j0_1

/-- On a j=0 ordinary curve with Cornacchia equation 4*p = t^2 + 3*y^2,
    being anomalous (trace t = 1, i.e., #E(F_p) = p) forces 4*p - 1 = 3*y^2. -/
theorem j0_anomalous_cornacchia (p t y : ℤ)
    (hcorn : 4 * p = t ^ 2 + 3 * y ^ 2) (hanom : t = 1) :
    4 * p - 1 = 3 * y ^ 2 := by
  subst hanom
  linarith

end R177_j0_1
