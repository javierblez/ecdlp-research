import Mathlib.Tactic.Ring

namespace R188_j0_1

/-- Exact Frobenius trace duality for any 2-cycle of elliptic curves (such as Pallas/Vesta):
    t_p + t_q = (p + 1 - q) + (q + 1 - p) = 2. -/
theorem pasta_cycle_trace_duality (p q : ℤ) :
    (p + 1 - q) + (q + 1 - p) = 2 := by
  ring

end R188_j0_1
