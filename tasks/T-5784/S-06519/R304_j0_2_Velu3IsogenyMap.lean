import Mathlib.Tactic

namespace ECDLP.R304J0

/-- Exact Vélu degree-3 isogeny `phi: E_b -> E_{-27b}` cleared-denominator curve preservation on `j = 0`. -/
theorem j0_velu_3isogeny_map {R : Type*} [CommRing R]
    (x y b : R) (h : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  linear_combination (x ^ 3 - 8 * b) ^ 2 * h

end ECDLP.R304J0
