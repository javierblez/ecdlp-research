import Mathlib.Tactic

namespace ECDLP.R343J0

/-- Exact $\mu_3$-orbit invariance of the non-vertical 3-torsion factor $x^3 + 4 b$ on $j = 0$. -/
theorem j0_divpoly3_mu3_orbit {R : Type*} [CommRing R] (ω x b : R) (hω : ω ^ 3 = 1) :
    (ω * x) ^ 3 + 4 * b = x ^ 3 + 4 * b := by
  linear_combination x ^ 3 * hω

end ECDLP.R343J0
