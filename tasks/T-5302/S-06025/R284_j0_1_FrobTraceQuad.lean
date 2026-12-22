import Mathlib.Tactic

namespace ECDLP.R284J0

/-- Quadratic extension Frobenius trace `t_2 = t^2 - 2*p` and norm `pi*(t - pi) = p`
    from the Frobenius characteristic polynomial `pi^2 - t*pi + p = 0`. -/
theorem j0_frob_trace_quad {R : Type*} [CommRing R]
    (pi t p : R)
    (hchar : pi ^ 2 - t * pi + p = 0) :
    (pi ^ 2 + (t - pi) ^ 2 = t ^ 2 - 2 * p) ∧ (pi * (t - pi) = p) := by
  refine ⟨?_, ?_⟩
  · linear_combination 2 * hchar
  · linear_combination -hchar

end ECDLP.R284J0
