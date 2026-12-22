import Mathlib.Tactic

namespace ECDLP.R316J0

/-- Exact `j`-invariant `j(E') = 54000` (Hilbert class polynomial for `D = -12`) of the 2-isogenous curve `Y^2 = X^3 - 15*r^2*X - 22*r^3`. -/
theorem j0_velu2_codomain_j54000 {R : Type*} [CommRing R] (r : R) :
    1728 * (4 * (-15 * r ^ 2) ^ 3) =
      54000 * (4 * (-15 * r ^ 2) ^ 3 + 27 * (-22 * r ^ 3) ^ 2) := by
  ring

end ECDLP.R316J0
