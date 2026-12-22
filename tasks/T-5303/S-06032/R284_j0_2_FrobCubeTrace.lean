import Mathlib.Tactic

namespace ECDLP.R284J0

/-- Cubic extension Frobenius trace `t_3 = t^3 - 3*p*t` from `pi^2 - t*pi + p = 0`. -/
theorem j0_frob_trace_cube {R : Type*} [CommRing R]
    (pi t p : R)
    (hchar : pi ^ 2 - t * pi + p = 0) :
    pi ^ 3 + (t - pi) ^ 3 = t ^ 3 - 3 * p * t := by
  linear_combination 3 * t * hchar

end ECDLP.R284J0
