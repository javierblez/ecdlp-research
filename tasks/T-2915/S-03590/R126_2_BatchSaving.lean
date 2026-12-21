import Mathlib

namespace T0001_R126_2

/-- Batch-verification generator-mul saving: collapsing `N ≥ 1` base-point scalar multiplications
into `1` combined base-point multiplication saves exactly `N - 1` scalar multiplications. -/
theorem batch_verify_generator_saving (N : ℕ) (hN : 1 ≤ N) :
    1 + (N - 1) = N := by
  omega

/-- Total point-multiplication count reduction: naive verification uses `2 * N` scalar muls
whereas batched verification uses `N + 1` scalar muls (saving `N - 1` scalar muls for `N ≥ 1`). -/
theorem batch_verify_total_muls (N : ℕ) (hN : 1 ≤ N) :
    (N + 1) + (N - 1) = 2 * N := by
  omega

end T0001_R126_2
