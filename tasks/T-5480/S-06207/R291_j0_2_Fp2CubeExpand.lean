import Mathlib.Tactic

namespace ECDLP.R291J0

/-- Exact `F_{p^2}` cubing expansion `(a + b*u)^3` under `u^2 = beta` for `G_2` sextic-twist evaluation. -/
theorem j0_fp2_cube_expand {R : Type*} [CommRing R]
    (a b u beta : R)
    (hu : u ^ 2 = beta) :
    (a + b * u) ^ 3 = (a ^ 3 + 3 * a * b ^ 2 * beta) + (3 * a ^ 2 * b + b ^ 3 * beta) * u := by
  linear_combination (3 * a * b ^ 2 + b ^ 3 * u) * hu

end ECDLP.R291J0
