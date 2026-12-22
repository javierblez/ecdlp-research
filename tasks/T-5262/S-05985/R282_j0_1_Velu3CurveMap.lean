import Mathlib.Tactic

namespace ECDLP.R282J0

/-- Exact degree-3 Velu isogeny `phi : (y^2 = x^3 + b) -> (Y^2 = X^3 - 27*b)`
    with kernel `{O, (0, +-sqrt(b))}`: clearing denominators `x^6` gives
    `(y * (x^3 - 8*b))^2 = (x^3 + 4*b)^3 - 27 * b * x^6`. -/
theorem j0_velu_3isogeny_curve {R : Type*} [CommRing R]
    (x y b : R)
    (hc : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  linear_combination (x ^ 3 - 8 * b) ^ 2 * hc

end ECDLP.R282J0
