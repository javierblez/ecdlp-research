import Mathlib.Tactic

namespace ECDLP.R279J0

/-- Cubic-line intersection factorization on `y^2 = x^3 + b`:
    Vieta relations `x1+x2+x3 = m^2`, `x1*x2+x2*x3+x3*x1 = -2*m*c`, `x1*x2*x3 = c^2 - b`
    yield `x^3 - m^2*x^2 - 2*m*c*x + (b - c^2) = (x - x1)*(x - x2)*(x - x3)`. -/
theorem j0_line_intersect_cubic {R : Type*} [CommRing R]
    (x x1 x2 x3 m c b : R)
    (h1 : x1 + x2 + x3 = m ^ 2)
    (h2 : x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * c)
    (h3 : x1 * x2 * x3 = c ^ 2 - b) :
    x ^ 3 - m ^ 2 * x ^ 2 - 2 * m * c * x + (b - c ^ 2) = (x - x1) * (x - x2) * (x - x3) := by
  linear_combination x ^ 2 * h1 - x * h2 + h3

end ECDLP.R279J0
