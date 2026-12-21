import Mathlib

theorem bsgs_amgm_nat (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
