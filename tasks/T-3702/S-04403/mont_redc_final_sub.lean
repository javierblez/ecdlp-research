import Mathlib

/-- If `N ≤ t < 2 * N`, one subtraction of `N` lands in `[0, N)`. -/
theorem mont_redc_final_sub (t N : ℤ) (hlt : t < 2 * N) (hge : N ≤ t) :
    0 ≤ t - N ∧ t - N < N := by
  constructor
  · linarith
  · linarith
