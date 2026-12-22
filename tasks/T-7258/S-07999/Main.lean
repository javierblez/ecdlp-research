import Mathlib

namespace ECDLP.R345J0

theorem H2a (p t u : ℤ) (h : 4 * p = t ^ 2 + 3 * u ^ 2) :
    (p + 1 - t) * (p + 1 + t) = (p - 1) ^ 2 + 3 * u ^ 2 := by
  linear_combination h

theorem H2b (p t u : ℤ) (h : 4 * p = t ^ 2 + 3 * u ^ 2) :
    (2 * (p + 1) - (t + 3 * u)) * (2 * (p + 1) + (t + 3 * u)) = 4 * (p - 1) ^ 2 + 3 * (t - u) ^ 2 := by
  linear_combination 4 * h

theorem H2c (p t u : ℤ) (h : 4 * p = t ^ 2 + 3 * u ^ 2) :
    (2 * (p + 1) - (t - 3 * u)) * (2 * (p + 1) + (t - 3 * u)) = 4 * (p - 1) ^ 2 + 3 * (t + u) ^ 2 := by
  linear_combination 4 * h

theorem H3 (p t u : ℤ) (hp : 1 ≤ p) (h : 4 * p = t ^ 2 + 3 * u ^ 2) :
    16 * (p - 1) ^ 6 ≤ ((p - 1) ^ 2 + 3 * u ^ 2) * (4 * (p - 1) ^ 2 + 3 * (t - u) ^ 2)
      * (4 * (p - 1) ^ 2 + 3 * (t + u) ^ 2) := by
  have hA : (p - 1) ^ 2 ≤ (p - 1) ^ 2 + 3 * u ^ 2 := by nlinarith [sq_nonneg u]
  have hB : 4 * (p - 1) ^ 2 ≤ 4 * (p - 1) ^ 2 + 3 * (t - u) ^ 2 := by nlinarith [sq_nonneg (t - u)]
  have hC : 4 * (p - 1) ^ 2 ≤ 4 * (p - 1) ^ 2 + 3 * (t + u) ^ 2 := by nlinarith [sq_nonneg (t + u)]
  calc 16 * (p - 1) ^ 6 = (p - 1) ^ 2 * (4 * (p - 1) ^ 2) * (4 * (p - 1) ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem main (p t u s1 s2 : ℤ) (hp : 1 ≤ p) (h : 4 * p = t ^ 2 + 3 * u ^ 2)
    (hs1 : 2 * s1 = t + 3 * u) (hs2 : 2 * s2 = t - 3 * u) :
    (p - 1) ^ 6 ≤ ((p + 1 - t) * (p + 1 + t)) * ((p + 1 - s1) * (p + 1 + s1))
      * ((p + 1 - s2) * (p + 1 + s2)) := by
  have hB : 4 * ((p + 1 - s1) * (p + 1 + s1)) = 4 * (p - 1) ^ 2 + 3 * (t - u) ^ 2 := by
    rw [← H2b p t u h]
    have e1 : 2 * (p + 1) - (t + 3 * u) = 2 * (p + 1 - s1) := by linarith
    have e2 : 2 * (p + 1) + (t + 3 * u) = 2 * (p + 1 + s1) := by linarith
    rw [e1, e2]; ring
  have hC : 4 * ((p + 1 - s2) * (p + 1 + s2)) = 4 * (p - 1) ^ 2 + 3 * (t + u) ^ 2 := by
    rw [← H2c p t u h]
    have e1 : 2 * (p + 1) - (t - 3 * u) = 2 * (p + 1 - s2) := by linarith
    have e2 : 2 * (p + 1) + (t - 3 * u) = 2 * (p + 1 + s2) := by linarith
    rw [e1, e2]; ring
  have h3 := H3 p t u hp h
  rw [← H2a p t u h, ← hB, ← hC] at h3
  nlinarith [h3]

end ECDLP.R345J0
