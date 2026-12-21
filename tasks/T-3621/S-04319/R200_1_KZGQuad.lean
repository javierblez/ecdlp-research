import Mathlib.Tactic.Ring

namespace R200_1

/-- Exact KZG quotient polynomial identity for degree-2 polynomials:
    f(x) - f(z) = (x - z) * (a*(x + z) + b) for f(x) = a*x^2 + b*x + c. -/
theorem kzg_quad_quotient (a b c x z : ℤ) :
    (a * x ^ 2 + b * x + c) - (a * z ^ 2 + b * z + c) = (x - z) * (a * (x + z) + b) := by
  ring

end R200_1
