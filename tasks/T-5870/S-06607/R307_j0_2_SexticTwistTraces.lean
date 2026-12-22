import Mathlib.Tactic

namespace ECDLP.R307J0

/-- All six sextic twists of a `j = 0` curve share the exact same `D = -3` CM norm `4*p = t^2 + 3*y^2`. -/
theorem j0_sextic_twist_cm_norm {R : Type*} [CommRing R] (t y : R) :
    ((t + 3 * y) ^ 2 + 3 * (t - y) ^ 2 = 4 * (t ^ 2 + 3 * y ^ 2)) ∧
    ((t - 3 * y) ^ 2 + 3 * (t + y) ^ 2 = 4 * (t ^ 2 + 3 * y ^ 2)) := by
  constructor <;> ring

end ECDLP.R307J0
