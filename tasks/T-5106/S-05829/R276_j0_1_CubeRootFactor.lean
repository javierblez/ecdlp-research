import Mathlib.Tactic

namespace ECDLP.R276J0

/-- Exact splitting of the j=0 2-torsion cubic `x^3 + b` into linear factors
    `(x - r) * (x - omega * r) * (x - omega^2 * r)` when `r^3 = -b` and `omega^2 + omega + 1 = 0`. -/
theorem j0_2torsion_cubic_split {R : Type*} [CommRing R]
    (x r b omega : R)
    (hr : r ^ 3 = -b)
    (hw : omega ^ 2 + omega + 1 = 0) :
    x ^ 3 + b = (x - r) * (x - omega * r) * (x - omega ^ 2 * r) := by
  have hw3 : omega ^ 3 = 1 := by linear_combination (omega - 1) * hw
  linear_combination
    hr + (x ^ 2 * r - x * r ^ 2 * omega) * hw + r ^ 3 * hw3

end ECDLP.R276J0
