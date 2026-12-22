import Mathlib.Tactic

namespace ECDLP.R286J0

/-- Pure cubic twist isomorphism `(x, y) |-> (c^2*x, d*y)` between `y^2 = x^3 + b`
    and `Y^2 = X^3 + b*d^2` when `c^3 = d`. -/
theorem j0_cubic_twist_iso {R : Type*} [CommRing R]
    (x y b c d : R)
    (hc : y ^ 2 = x ^ 3 + b)
    (hcu : c ^ 3 = d) :
    (d * y) ^ 2 = (c ^ 2 * x) ^ 3 + b * d ^ 2 := by
  linear_combination d ^ 2 * hc - x ^ 3 * (c ^ 3 + d) * hcu

end ECDLP.R286J0
