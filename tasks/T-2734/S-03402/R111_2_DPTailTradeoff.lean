import Mathlib

namespace R111_2_DPTailTradeoff

/-- Exact parallel distinguished-point (DP) memory-tail product identity:
if `M = θ * T_coll` and `T_tail = W / θ` (`θ > 0`), then `M * T_tail = W * T_coll`. -/
theorem dp_memory_tail_product (θ W T_coll : ℚ) (hθ : θ ≠ 0) :
    (θ * T_coll) * (W / θ) = W * T_coll := by
  field_simp [hθ]

/-- Exact AM-GM lower bound on `M + T_tail` whenever `M * T_tail = W * T_coll`:
`4 * W * T_coll ≤ (M + T_tail)^2`. -/
theorem dp_memory_tail_am_gm (W T_coll M T_tail : ℚ)
    (hprod : M * T_tail = W * T_coll) :
    4 * W * T_coll ≤ (M + T_tail) ^ 2 := by
  have hsq : 0 ≤ (M - T_tail) ^ 2 := sq_nonneg (M - T_tail)
  nlinarith

/-- Parallel linear speedup bound: if `W > 0` walkers each perform `S` steps for total work
`T = W * S`, wall-clock depth `S` satisfies `W * S = T`. -/
theorem parallel_work_depth_identity (W S T : ℚ) (h : T = W * S) (hW : W ≠ 0) :
    S = T / W := by
  field_simp [hW]
  linarith

end R111_2_DPTailTradeoff
