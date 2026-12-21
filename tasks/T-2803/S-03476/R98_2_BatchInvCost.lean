import Mathlib

namespace R98_2_BatchInvCost

/-- Exact Montgomery batch-inversion cost dominance: whenever `n ≥ 2` and `3 * M < I`,
batch inversion `3 * (n - 1) * M + I` is strictly cheaper than `n` independent inversions `n * I`. -/
theorem batch_inv_cheaper_than_individual (n : ℕ) (M I : ℚ)
    (hn : 2 ≤ n) (hI : 3 * M < I) :
    3 * ((n : ℚ) - 1) * M + I < (n : ℚ) * I := by
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  nlinarith

/-- Amortized per-element inversion cost approaches `3 * M` from above as `n` grows. -/
theorem batch_inv_amortized_gt_3M (n : ℕ) (M I : ℚ) (hn : 0 < n) (hI : 3 * M < I) :
    3 * M < (3 * ((n : ℚ) - 1) * M + I) / (n : ℚ) := by
  have hnp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [lt_div_iff₀ hnp]
  linarith

end R98_2_BatchInvCost
