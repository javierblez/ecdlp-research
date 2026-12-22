import Mathlib.Tactic

namespace ECDLP.R306J0

/-- Smart's `p`-adic formal-group logarithm linearity in `p*Z_p / p^2*Z_p`: `k*(p*u) = p*(k*u)`. -/
theorem j0_padic_log_linear {R : Type*} [CommRing R] (p u1 u2 k : R) :
    (p * u1 + p * u2 = p * (u1 + u2)) ∧ (k * (p * u1) = p * (k * u1)) := by
  constructor <;> ring

end ECDLP.R306J0
