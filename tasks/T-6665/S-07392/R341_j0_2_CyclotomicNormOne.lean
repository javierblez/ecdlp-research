import Mathlib.Tactic

namespace ECDLP.R341J0

/-- Exact quadratic-extension conjugation norm `(u + v*w)*(u - v*w) = u^2 - gamma*v^2` for `F_{p^12} / F_{p^6}` cyclotomic inversion. -/
theorem j0_cyclotomic_conj_norm {R : Type*} [CommRing R] (u v γ w : R) (hw : w ^ 2 = γ) :
    (u + v * w) * (u - v * w) = u ^ 2 - γ * v ^ 2 := by
  linear_combination -v ^ 2 * hw

end ECDLP.R341J0
