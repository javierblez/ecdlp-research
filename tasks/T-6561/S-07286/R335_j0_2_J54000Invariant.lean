import Mathlib.Tactic

namespace ECDLP.R335J0

/-- Exact discriminant `-432*r^6` and `j = 54000` (CM discriminant `-12`) invariant of the 2-isogenous curve `Y^2 = X^3 - 15*r^2*X - 22*r^3`. -/
theorem j0_velu2_j54000 {R : Type*} [CommRing R] (r : R) :
    4 * (-15 * r ^ 2) ^ 3 + 27 * (-22 * r ^ 3) ^ 2 = -432 * r ^ 6 ∧
    1728 * (4 * (-15 * r ^ 2) ^ 3) = 54000 * (4 * (-15 * r ^ 2) ^ 3 + 27 * (-22 * r ^ 3) ^ 2) := by
  constructor <;> ring

end ECDLP.R335J0
