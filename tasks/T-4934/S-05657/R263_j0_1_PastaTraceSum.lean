import Mathlib.Tactic

namespace ECDLP.R263J0

/-- 2-cycle Frobenius trace sum and difference identities (Pallas / Vesta Pasta cycle):
    given `t_p = p + 1 - q` and `t_q = q + 1 - p`, we have `t_p + t_q = 2` and `t_p - t_q = 2 * (p - q)`. -/
theorem pasta_cycle_trace_sum_diff {R : Type*} [CommRing R]
    (p q t_p t_q : R)
    (htp : t_p = p + 1 - q)
    (htq : t_q = q + 1 - p) :
    (t_p + t_q = 2) ∧ (t_p - t_q = 2 * (p - q)) := by
  refine ⟨?_, ?_⟩
  · linear_combination htp + htq
  · linear_combination htp - htq

end ECDLP.R263J0
