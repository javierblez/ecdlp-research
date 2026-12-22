import Mathlib.Tactic

namespace ECDLP.R307J0

/-- Quadratic twist order sum `#E + #E' = 2*p + 2` and twist curve equation `y'^2 = (d*x)^3 + b*d^3`. -/
theorem j0_quad_twist_sum {R : Type*} [CommRing R] (p t x b d yp : R) :
    ((p + 1 - t) + (p + 1 - (-t)) = 2 * p + 2) ∧
    (yp ^ 2 = (d * x) ^ 3 + b * d ^ 3 ↔ yp ^ 2 = d ^ 3 * (x ^ 3 + b)) := by
  refine ⟨by ring, ?_⟩
  constructor <;> (intro h; linear_combination h)

end ECDLP.R307J0
