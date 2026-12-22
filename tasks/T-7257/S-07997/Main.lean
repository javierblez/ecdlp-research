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

theorem H2 (p t u : ℤ) (h : 4 * p = t ^ 2 + 3 * u ^ 2) :
    (p + 1 - t) * (p + 1 + t) = (p - 1) ^ 2 + 3 * u ^ 2 ∧
    (2 * (p + 1) - (t + 3 * u)) * (2 * (p + 1) + (t + 3 * u)) = 4 * (p - 1) ^ 2 + 3 * (t - u) ^ 2 ∧
    (2 * (p + 1) - (t - 3 * u)) * (2 * (p + 1) + (t - 3 * u)) = 4 * (p - 1) ^ 2 + 3 * (t + u) ^ 2 :=
  ⟨H2a p t u h, H2b p t u h, H2c p t u h⟩

end ECDLP.R345J0
