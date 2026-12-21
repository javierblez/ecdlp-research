import Mathlib.Tactic.Ring

namespace R209_j0_2

/-- Inflection 3-torsion root psi_3(0) = 0 on j=0 elliptic curves y^2 = x^3 + b
    over any CommRing. -/
theorem divpoly3_j0_zero {R : Type*} [CommRing R] (b : R) :
    (3 : R) * 0 ^ 4 + 12 * b * 0 = 0 := by
  ring

end R209_j0_2
