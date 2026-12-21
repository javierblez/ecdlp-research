import Mathlib

namespace R111_1_MultiTargetBound

/-- Multi-target collision probability union bound: if `T` random walk queries are checked
against `N` target points in a group of size `r > 0`, and each step `t < T` has collision
probability at most `(t + N) / r`, then total hitting probability satisfies
`sum_{t=0}^{T-1} (t + N) = T*(T-1)/2 + T*N` (in `2*sum = T*(T-1) + 2*T*N`). -/
theorem multi_target_pair_sum (T N : ℕ) :
    2 * (∑ t ∈ Finset.range T, (t + N)) = T * (T - 1) + 2 * T * N := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Amortized per-target work lower bound: if `N` targets are solved with total work `T`
satisfying `T^2 * N ≥ c * r * N^2` (i.e., `T ≥ sqrt(c * r * N)`), then amortized work
per target `T_avg = T / N` satisfies `c * r ≤ N * T_avg^2`. -/
theorem amortized_work_lower_bound (r N : ℕ) (c T : ℚ)
    (hN : 0 < N) (hwork : c * (r : ℚ) * (N : ℚ) ≤ T ^ 2) :
    c * (r : ℚ) ≤ (N : ℚ) * (T / (N : ℚ)) ^ 2 := by
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hNe : (N : ℚ) ≠ 0 := ne_of_gt hNq
  have heq : (N : ℚ) * (T / (N : ℚ)) ^ 2 = T ^ 2 / (N : ℚ) := by field_simp [hNe]
  rw [heq, le_div_iff₀ hNq]
  exact hwork

end R111_1_MultiTargetBound
