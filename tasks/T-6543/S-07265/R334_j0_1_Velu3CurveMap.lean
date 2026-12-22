import Mathlib.Tactic

namespace ECDLP.R334J0

/-- Exact algebraic curve-map identity for the separable 3-isogeny `E_b -> E_{-27b}` on `j = 0`. -/
theorem j0_velu3_curve_map {R : Type*} [CommRing R] (x b : R) :
    (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by
  ring

end ECDLP.R334J0
