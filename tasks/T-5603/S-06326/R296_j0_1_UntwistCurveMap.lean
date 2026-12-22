import Mathlib.Tactic

namespace ECDLP.R296J0

/-- Sextic-twist untwist map `psi(x', y') = (x'*w^2, y'*w^3)` embeds `G_2: y'^2 = x'^3 + b/xi` into `E(F_{p^12}): y^2 = x^3 + b`. -/
theorem j0_untwist_curve_map {R : Type*} [CommRing R]
    (xp yp b w xi : R)
    (hcur : yp ^ 2 * xi = xp ^ 3 * xi + b)
    (hw : w ^ 6 = xi) :
    (yp * w ^ 3) ^ 2 = (xp * w ^ 2) ^ 3 + b := by
  linear_combination (yp ^ 2 - xp ^ 3) * hw + hcur

end ECDLP.R296J0
