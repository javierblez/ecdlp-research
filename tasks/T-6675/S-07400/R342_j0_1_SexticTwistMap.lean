import Mathlib.Tactic

namespace ECDLP.R342J0

/-- Exact D-type sextic-twist isomorphism `(x, y) -> (w^2*x, w^3*y)` mapping `G2` from `E'(F_{p^2})` to `E(F_{p^12})`. -/
theorem j0_sextic_twist_d_map {R : Type*} [CommRing R] (x y w b b' : R)
    (hb : w ^ 6 * b' = b) (hE : y ^ 2 = x ^ 3 + b') :
    (w ^ 3 * y) ^ 2 = (w ^ 2 * x) ^ 3 + b := by
  linear_combination w ^ 6 * hE + hb

end ECDLP.R342J0
