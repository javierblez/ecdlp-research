import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R206_j0_1

/-- Cubic Frobenius power reduction: if pi^2 - t*pi + p = 0 in a CommRing,
    then pi^3 = (t^2 - p)*pi - t*p (used in Fp^k Frobenius recurrence). -/
theorem frobenius_cube_reduce {R : Type*} [CommRing R] (pi t p : R)
    (hchar : pi ^ 2 - t * pi + p = 0) :
    pi ^ 3 = (t ^ 2 - p) * pi - t * p := by
  linear_combination (pi + t) * hchar

end R206_j0_1
