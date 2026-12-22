import Mathlib.Tactic

namespace ECDLP.R246J0

/-- Quadratic-twist complementarity on j=0 curves `E_b : y^2 = x^3 + b`:
    for `x' = -x`, the twist RHS `(-x)^3 - b` equals `-(x^3 + b)`,
    so whenever `y'^2 = -(x^3 + b)`, the point `(-x, y')` lies on `E_{-b}`. -/
theorem j0_quadratic_twist_decomp {R : Type*} [CommRing R]
    (x y' b : R)
    (hy' : y' ^ 2 = -(x ^ 3 + b)) :
    y' ^ 2 = (-x) ^ 3 - b := by
  linear_combination hy'

end ECDLP.R246J0
