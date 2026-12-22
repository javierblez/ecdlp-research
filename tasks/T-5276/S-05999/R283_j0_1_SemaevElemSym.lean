import Mathlib.Tactic

namespace ECDLP.R283J0

/-- Elementary-symmetric identity for the j=0 3-variable Semaev summation polynomial:
    `f_3(x1, x2, x3) = e2^2 - 4 * e1 * (e3 + b)`. -/
theorem j0_semaev_f3_elem_sym {R : Type*} [CommRing R]
    (x1 x2 x3 b : R) :
    (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
      ((x1 * x2) ^ 2 - 4 * b * (x1 + x2)) =
    (x1 * x2 + x2 * x3 + x3 * x1) ^ 2 - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b) := by
  ring

end ECDLP.R283J0
