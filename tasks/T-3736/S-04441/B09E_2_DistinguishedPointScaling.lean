import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B09E_2

/-- van Oorschot-Wiener (1999) parallel distinguished-point wall-clock time `T(m) = L/m + 1/θ`
    is strictly decreasing in the number of processors `m`. -/
theorem dp_wall_clock_strict_speedup (L θ m1 m2 : ℚ)
    (hL : 0 < L) (hm1 : 0 < m1) (hm12 : m1 < m2) :
    L / m2 + 1 / θ < L / m1 + 1 / θ := by
  have hm2 : 0 < m2 := lt_trans hm1 hm12
  have hdiv : L / m2 < L / m1 := by
    rw [div_lt_div_iff₀ hm2 hm1]
    nlinarith
  linarith

/-- Total parallel distinguished-point work `W(m) = m * (L/m + 1/θ) = L + m/θ`, and choosing
    DP density `θ ≥ m / (ε * L)` guarantees the extra post-collision detection work `m / θ`
    is at most `ε * L`. -/
theorem dp_total_work_and_overhead_bound (L θ m ε : ℚ)
    (hL : 0 < L) (hθ : 0 < θ) (hm : 0 < m) (hε : 0 < ε)
    (hdensity : m / (ε * L) ≤ θ) :
    m * (L / m + 1 / θ) = L + m / θ ∧ m / θ ≤ ε * L := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hεL : 0 < ε * L := mul_pos hε hL
  constructor
  · rw [mul_add, mul_div_cancel₀ L hmne, mul_one_div]
  · have h1 : m ≤ θ * (ε * L) := (div_le_iff₀ hεL).mp hdensity
    rw [div_le_iff₀ hθ]
    linarith

end B09E_2
