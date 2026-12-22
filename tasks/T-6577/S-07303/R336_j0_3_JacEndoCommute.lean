import Mathlib.Tactic

namespace ECDLP.R336J0

/-- Exact Jacobian-coordinate GLV `mu_3` endomorphism preservation `(X, Y, Z) -> (w*X, Y, Z)` on `j = 0`. -/
theorem j0_jac_glv_endo {R : Type*} [CommRing R] (X Y Z b ω : R)
    (hω : ω ^ 3 = 1) (h : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    Y ^ 2 = (ω * X) ^ 3 + b * Z ^ 6 := by
  linear_combination h - X ^ 3 * hω

end ECDLP.R336J0
