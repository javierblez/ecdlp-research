import Mathlib.Tactic.Ring

namespace R215_j0_1

/-- Exact Barreto-Naehrig (BN) CM norm equation D = 3:
    4*p(u) - t(u)^2 = 3 * (6*u^2 + 4*u + 1)^2 over any CommRing. -/
theorem bn_cm_norm_eq {R : Type*} [CommRing R] (u : R) :
    4 * (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) - (6 * u ^ 2 + 1) ^ 2 =
    3 * (6 * u ^ 2 + 4 * u + 1) ^ 2 := by
  ring

end R215_j0_1
