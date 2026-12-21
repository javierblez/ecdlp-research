import Mathlib

namespace KzgQuotient

/-- Linear KZG evaluation quotient: the remainder difference factors by (x - z). -/
theorem kzg_linear_quotient (a b x z : ℤ) :
    (a * x + b) - (a * z + b) = a * (x - z) := by
  ring

end KzgQuotient
