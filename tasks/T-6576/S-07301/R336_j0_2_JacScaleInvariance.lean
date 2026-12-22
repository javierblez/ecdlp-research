import Mathlib.Tactic

namespace ECDLP.R336J0

/-- Exact Jacobian weighted projective equivalence `(X, Y, Z) ~ (lam^2*X, lam^3*Y, lam*Z)` on `j = 0`. -/
theorem j0_jac_scale_equiv {R : Type*} [CommRing R] (X Y Z b lam : R)
    (h : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (lam ^ 3 * Y) ^ 2 = (lam ^ 2 * X) ^ 3 + b * (lam * Z) ^ 6 := by
  linear_combination lam ^ 6 * h

end ECDLP.R336J0
