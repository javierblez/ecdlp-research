import Mathlib.Tactic.Ring

namespace R223_1

/-- Exact quadratic Bezout quotient factorization for KZG polynomial openings:
    (a2*X^2 + a1*X + a0) - (a2*z^2 + a1*z + a0) = (X - z) * (a2*(X + z) + a1). -/
theorem kzg_quad_quotient (a0 a1 a2 X z : ℤ) :
    (a2 * X ^ 2 + a1 * X + a0) - (a2 * z ^ 2 + a1 * z + a0) =
    (X - z) * (a2 * (X + z) + a1) := by
  ring

end R223_1
