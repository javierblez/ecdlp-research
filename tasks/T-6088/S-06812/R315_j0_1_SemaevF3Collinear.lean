import Mathlib.Tactic

namespace ECDLP.R315J0

/-- Exact `j = 0` 3rd Semaev summation polynomial vanishes on any collinear triple `(x1, x2, x3)`. -/
theorem j0_semaev_f3_collinear {R : Type*} [CommRing R]
    (x1 x2 x3 m c b : R)
    (he1 : x1 + x2 + x3 = m ^ 2)
    (he2 : x1 * x2 + x1 * x3 + x2 * x3 = -2 * m * c)
    (he3 : x1 * x2 * x3 = c ^ 2 - b) :
    (x1 * x2 + x1 * x3 + x2 * x3) ^ 2 - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b) = 0 := by
  rw [he1, he2, he3]
  ring

end ECDLP.R315J0
