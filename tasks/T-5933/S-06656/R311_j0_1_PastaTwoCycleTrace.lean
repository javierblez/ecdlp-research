import Mathlib.Tactic

namespace ECDLP.R311J0

/-- Exact 2-cycle Frobenius trace sum identity `t_Pallas + t_Vesta = 2` for any elliptic-curve 2-cycle. -/
theorem j0_pasta_two_cycle_trace {R : Type*} [CommRing R] (p1 p2 : R) :
    (p1 + 1 - p2) + (p2 + 1 - p1) = 2 := by
  ring

end ECDLP.R311J0
