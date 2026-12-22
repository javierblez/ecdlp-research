import Mathlib.Tactic

namespace ECDLP.R315J0

/-- Exact doubling specialization of `j = 0` Semaev `f_3`: `f_3(x, x, x2) = x*(x^3 - 8*b) - 4*(x^3 + b)*x2`. -/
theorem j0_semaev_f3_doubling_limit {R : Type*} [CommRing R] (x x2 b : R) :
    (x * x + x * x2 + x * x2) ^ 2 - 4 * (x + x + x2) * (x * x * x2 + b) =
      x * (x ^ 3 - 8 * b) - 4 * (x ^ 3 + b) * x2 := by
  ring

end ECDLP.R315J0
