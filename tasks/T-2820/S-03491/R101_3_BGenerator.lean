import Mathlib

namespace R101_3_BGenerator

/-- If `b` is a 6th power (`b = u^6`), then `b` is both a square `(u^3)^2` and a cube `(u^2)^3`,
which would force both 2-torsion and 3-torsion (cofactor `6 ∣ #E(F_p)`). -/
theorem sixth_power_is_sq_and_cube {R : Type*} [CommRing R] (u : R) :
    u ^ 6 = (u ^ 3) ^ 2 ∧ u ^ 6 = (u ^ 2) ^ 3 := by
  constructor <;> ring

end R101_3_BGenerator
