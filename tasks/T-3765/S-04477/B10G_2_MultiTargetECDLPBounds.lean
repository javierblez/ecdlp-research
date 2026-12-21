import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B10G_2

/-- Multi-target ECDLP squared-work speedup: solving `m` targets jointly costs squared work
    `m * r` vs independent `m^2 * r`, giving exact squared speedup factor `m` and strictly
    lower amortized squared cost per target `r / m < r` for every `m ≥ 2`. -/
theorem multitarget_speedup_and_amortized (r m : ℚ) (hr : 0 < r) (hm : 2 ≤ m) :
    (m ^ 2 * r) / (m * r) = m ∧ r / m < r := by
  have hmpos : 0 < m := by linarith
  have hmr : m * r ≠ 0 := ne_of_gt (mul_pos hmpos hr)
  constructor
  · rw [div_eq_iff hmr]
    ring
  · rw [div_lt_iff₀ hmpos]
    nlinarith

/-- Monotonicity of first-target ECDLP compromise cost: for any group order `r > 0`, increasing
    the simultaneous target pool `0 < m1 < m2` strictly lowers the expected squared work `r / m`
    to compromise at least one target, and `m * (r / m) = r`. -/
theorem multitarget_first_hit_monotonicity (r m1 m2 : ℚ)
    (hr : 0 < r) (hm1 : 0 < m1) (hm12 : m1 < m2) :
    r / m2 < r / m1 ∧ m1 * (r / m1) = r := by
  have hm2 : 0 < m2 := lt_trans hm1 hm12
  constructor
  · rw [div_lt_div_iff₀ hm2 hm1]
    nlinarith
  · exact mul_div_cancel₀ r (ne_of_gt hm1)

end B10G_2
