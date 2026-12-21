import Mathlib

namespace R88_1_SexticTraces

/-- Sum of the six doubled sextic-twist Frobenius traces on `j = 0` CM curves is identically `0`. -/
theorem sextic_trace_sum_zero (t v : ℤ) :
    (2 * t) + (t + 3 * v) + (t - 3 * v) + (-2 * t) + (-t - 3 * v) + (-t + 3 * v) = 0 := by
  ring

/-- Sum of squares of the six doubled sextic-twist traces equals `12 * (t^2 + 3 * v^2) = 48 * p`. -/
theorem sextic_trace_sq_sum (t v : ℤ) :
    (2 * t) ^ 2 + (t + 3 * v) ^ 2 + (t - 3 * v) ^ 2 +
      (-2 * t) ^ 2 + (-t - 3 * v) ^ 2 + (-t + 3 * v) ^ 2 = 12 * (t ^ 2 + 3 * v ^ 2) := by
  ring

/-- Sum of the six doubled sextic-twist group orders `2 * (p + 1) - τ_i` equals `12 * (p + 1)`. -/
theorem sextic_order_sum (p t v : ℤ) :
    (2 * (p + 1) - 2 * t) + (2 * (p + 1) - (t + 3 * v)) + (2 * (p + 1) - (t - 3 * v)) +
    (2 * (p + 1) - (-2 * t)) + (2 * (p + 1) - (-t - 3 * v)) + (2 * (p + 1) - (-t + 3 * v)) =
    12 * (p + 1) := by
  ring

end R88_1_SexticTraces
