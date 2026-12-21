import Mathlib.Tactic.Ring

namespace R210_j0_3

/-- Short Weierstrass j-invariant numerator vanishes identically at a = 0:
    1728 * (4 * 0^3) = 0 over any CommRing. -/
theorem j0_jinv_numerator_zero {R : Type*} [CommRing R] :
    (1728 : R) * (4 * 0 ^ 3) = 0 := by
  ring

end R210_j0_3
