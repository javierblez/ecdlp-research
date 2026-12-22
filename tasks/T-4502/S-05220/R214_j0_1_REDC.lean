import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace R214_j0_1

/-- Montgomery REDC divisibility congruence over any CommRing:
    if T + m * N = t * Rd, then t * Rd - T = m * N. -/
theorem montgomery_redc_cong {R : Type*} [CommRing R] (T m N t Rd : R)
    (h : T + m * N = t * Rd) : t * Rd - T = m * N := by
  linear_combination -h

end R214_j0_1
