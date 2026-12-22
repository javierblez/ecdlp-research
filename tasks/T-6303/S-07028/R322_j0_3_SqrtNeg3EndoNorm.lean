import Mathlib.Tactic

namespace ECDLP.R322J0

/-- Exact `j=0` `sqrt(-3)` endomorphism twist isomorphism: for `s^2 = -3`, `E_{-27*b}` equals `E_{b*s^6}`. -/
theorem j0_sqrt_neg3_endo_twist {R : Type*} [CommRing R]
    (X Y b s : R) (hcur : Y ^ 2 = X ^ 3 - 27 * b) (hs : s ^ 2 = -3) :
    Y ^ 2 = X ^ 3 + b * s ^ 6 := by
  linear_combination hcur - b * (s ^ 4 - 3 * s ^ 2 + 9) * hs

end ECDLP.R322J0
