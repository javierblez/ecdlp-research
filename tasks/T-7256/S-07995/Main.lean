import Mathlib

namespace ECDLP.R345J0

theorem H1 (p t u : ℤ) (h : 4 * p = t ^ 2 + 3 * u ^ 2) :
    (2 * t) ^ 2 + (t + 3 * u) ^ 2 + (t - 3 * u) ^ 2 = 24 * p := by
  linear_combination (-6) * h

theorem H1_traces (p t u s1 s2 : ℤ) (h : 4 * p = t ^ 2 + 3 * u ^ 2)
    (hs1 : 2 * s1 = t + 3 * u) (hs2 : 2 * s2 = t - 3 * u) :
    t ^ 2 + (-t) ^ 2 + s1 ^ 2 + (-s1) ^ 2 + s2 ^ 2 + (-s2) ^ 2 = 12 * p := by
  have h1 : 4 * s1 ^ 2 = (t + 3 * u) ^ 2 := by rw [← hs1]; ring
  have h2 : 4 * s2 ^ 2 = (t - 3 * u) ^ 2 := by rw [← hs2]; ring
  nlinarith [h, h1, h2]

theorem H1_trace_sum (t s1 s2 : ℤ) :
    t + (-t) + s1 + (-s1) + s2 + (-s2) = 0 := by ring

theorem H1_order_sum (p t s1 s2 : ℤ) :
    (p + 1 - t) + (p + 1 - (-t)) + (p + 1 - s1) + (p + 1 - (-s1)) + (p + 1 - s2) + (p + 1 - (-s2))
      = 6 * (p + 1) := by ring

end ECDLP.R345J0
