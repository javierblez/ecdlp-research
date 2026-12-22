import Mathlib.Tactic

namespace ECDLP.R328J0

/-- Exact `F_{p^2}` Frobenius trace `t_2 = t^2 - 2*p` and norm `pi*(t - pi) = p` from `pi^2 = t*pi - p`. -/
theorem j0_frob_trace_sq {R : Type*} [CommRing R]
    (pi t p : R) (hpi : pi ^ 2 = t * pi - p) :
    (pi ^ 2 + (t - pi) ^ 2 = t ^ 2 - 2 * p) ∧ (pi * (t - pi) = p) := by
  constructor
  · linear_combination 2 * hpi
  · linear_combination -hpi

end ECDLP.R328J0
