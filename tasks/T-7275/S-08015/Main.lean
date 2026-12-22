import Mathlib

namespace ECDLP.R320

theorem H2 (N m G : ℤ) (h : N ≤ m * G) : 4 * N ≤ (m + G) ^ 2 := by
  nlinarith [sq_nonneg (m - G)]

theorem H2_nat (N m G : ℕ) (h : N ≤ m * G) : 4 * N ≤ (m + G) ^ 2 := by
  have h' : (N : ℤ) ≤ (m : ℤ) * (G : ℤ) := by exact_mod_cast h
  have := H2 N m G h'
  exact_mod_cast this

end ECDLP.R320
