import Mathlib

namespace R98_3_BatchParallel

/-- Parallel batch-addition accounting: advancing `W` affine walkers with Montgomery batch
inversion costs `W * A_noinv + 3 * (W - 1) * M + I`, strictly less than `W * (A_noinv + I)`
whenever `W ≥ 2` and `3 * M < I`. -/
theorem parallel_batch_add_faster (W : ℕ) (A_noinv M I : ℚ)
    (hW : 2 ≤ W) (hI : 3 * M < I) :
    (W : ℚ) * A_noinv + 3 * ((W : ℚ) - 1) * M + I < (W : ℚ) * (A_noinv + I) := by
  have h1 : (0 : ℚ) < (W : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (W : ℚ) := by exact_mod_cast hW
    linarith
  nlinarith

end R98_3_BatchParallel
