import Mathlib.Tactic

namespace ECDLP.R342J0

/-- Exact M-type sextic-twist curve preservation `(X, Y) -> (w^2*X, w^3*Y)` onto `y^2 = x^3 + b*w^6`. -/
theorem j0_sextic_twist_m_map {R : Type*} [CommRing R] (X Y w b : R)
    (hE : Y ^ 2 = X ^ 3 + b) :
    (w ^ 3 * Y) ^ 2 = (w ^ 2 * X) ^ 3 + b * w ^ 6 := by
  linear_combination w ^ 6 * hE

end ECDLP.R342J0
