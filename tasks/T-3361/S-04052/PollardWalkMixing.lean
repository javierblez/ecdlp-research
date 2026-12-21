import Mathlib.Tactic

/-!
# Pollard Birthday Exponential Bound, `r`-Adding Walk Diversity, and Rho-Cycle Structure (D-01)

Original Lean 4 + Mathlib formalization of the exact birthday collision probability
upper bound, Teske `r`-adding walk non-collision diversity, and rho-shape cycle law:

1. `pollard_birthday_exp_bound`: for any `N > 0` and `k ≤ N`,
   `∏ i ∈ Finset.range k, (1 - (i : ℝ) / N) ≤ Real.exp (-(∑ i ∈ Finset.range k, (i : ℝ)) / N)`.
2. `gauss_sum_nat_real`: `∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2`.
3. `pollard_birthday_closed_bound`: combining (1) and (2),
   `∏ i ∈ Finset.range k, (1 - (i : ℝ) / N) ≤ Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (2 * N))`.
4. `teske_diversity_beats_pollard3`: exact non-collision step diversity `1 - 1 / r`
   strictly exceeds Pollard's 3-partition `2 / 3` for all `r > 3` (`r = 20` gives `19 / 20`).
5. `teske_cost_monotone`: for `0 < a ≤ b` and `c ≥ 0`, `√(c / b) ≤ √(c / a)`.
6. `rho_first_repeat_period`: for any deterministic map `step : S → S`, if
   `step^[t + c] x0 = step^[t] x0`, then `step^[t + q * c + r] x0 = step^[t + r] x0`
   for all `q, r : ℕ` (exact eventual periodicity of Pollard rho walks).
-/

namespace PollardWalkMixing

/-- **1. Product-to-exponential birthday survival bound**. -/
theorem pollard_birthday_exp_bound {N : ℝ} (hN : 0 < N) :
    ∀ k : ℕ, (k : ℝ) ≤ N →
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / N) ≤
        Real.exp (-(∑ i ∈ Finset.range k, (i : ℝ)) / N) := by
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : (m : ℝ) ≤ N := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      linarith
    have hnn_prev : 0 ≤ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / N) := by
      apply Finset.prod_nonneg
      intro i hi
      have him : (i : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
      have : (i : ℝ) / N ≤ 1 := (div_le_one hN).mpr (by linarith)
      linarith
    have hstep_nn : 0 ≤ 1 - (m : ℝ) / N := by
      have : (m : ℝ) / N ≤ 1 := (div_le_one hN).mpr hm
      linarith
    have hstep_exp : 1 - (m : ℝ) / N ≤ Real.exp (-((m : ℝ) / N)) := by
      have := Real.add_one_le_exp (-((m : ℝ) / N))
      linarith
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    calc (∏ i ∈ Finset.range m, (1 - (i : ℝ) / N)) * (1 - (m : ℝ) / N)
        ≤ Real.exp (-(∑ i ∈ Finset.range m, (i : ℝ)) / N) * Real.exp (-((m : ℝ) / N)) :=
          mul_le_mul (ih hm) hstep_exp hstep_nn (by positivity)
      _ = Real.exp (-(∑ i ∈ Finset.range m, (i : ℝ)) / N + -((m : ℝ) / N)) :=
          (Real.exp_add _ _).symm
      _ = Real.exp (-((∑ i ∈ Finset.range m, (i : ℝ)) + (m : ℝ)) / N) := by
          congr 1; ring

/-- **2. Gauss sum in `ℝ`**: `∑_{i < k} i = k * (k - 1) / 2`. -/
theorem gauss_sum_nat_real :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, gauss_sum_nat_real k]
    push_cast; ring

/-- **3. Closed-form birthday survival bound**: `∏ (1 - i/N) ≤ exp(-k*(k-1)/(2N))`. -/
theorem pollard_birthday_closed_bound {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : (k : ℝ) ≤ N) :
    ∏ i ∈ Finset.range k, (1 - (i : ℝ) / N) ≤
      Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (2 * N)) := by
  have h := pollard_birthday_exp_bound hN k hk
  rw [gauss_sum_nat_real k] at h
  have heq : -((k : ℝ) * ((k : ℝ) - 1) / 2) / N = -((k : ℝ) * ((k : ℝ) - 1)) / (2 * N) := by ring
  rwa [heq] at h

/-- **4. Teske `r`-adding diversity exceeds Pollard 3-partition for all `r > 3`**. -/
theorem teske_diversity_beats_pollard3 {r : ℝ} (hr : 3 < r) :
    (2 : ℝ) / 3 < 1 - 1 / r ∧ (1 : ℝ) - 1 / 20 = 19 / 20 := by
  constructor
  · have h1 : 1 / r < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hr
    linarith
  · norm_num

/-- **5. Monotonicity of expected collision steps in diversity factor**. -/
theorem teske_cost_monotone {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (c / b) ≤ Real.sqrt (c / a) :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hc ha hab)

/-- **6. Exact eventual periodicity of Pollard rho walks**. -/
theorem rho_first_repeat_period {S : Type*} (step : S → S) (x0 : S) {t c : ℕ}
    (hrep : step^[t + c] x0 = step^[t] x0) :
    ∀ q r : ℕ, step^[t + q * c + r] x0 = step^[t + r] x0 := by
  intro q
  have hbase : ∀ q : ℕ, step^[t + q * c] x0 = step^[t] x0 := by
    intro q
    induction q with
    | zero => simp
    | succ m ih =>
      calc step^[t + (m + 1) * c] x0
          = step^[c + (t + m * c)] x0 := by congr 1; ring
        _ = step^[c] (step^[t + m * c] x0) := Function.iterate_add_apply step c _ x0
        _ = step^[c] (step^[t] x0) := by rw [ih]
        _ = step^[c + t] x0 := (Function.iterate_add_apply step c t x0).symm
        _ = step^[t + c] x0 := by congr 1; ring
        _ = step^[t] x0 := hrep
  intro r
  calc step^[t + q * c + r] x0
      = step^[r + (t + q * c)] x0 := by congr 1; ring
    _ = step^[r] (step^[t + q * c] x0) := Function.iterate_add_apply step r _ x0
    _ = step^[r] (step^[t] x0) := by rw [hbase q]
    _ = step^[r + t] x0 := (Function.iterate_add_apply step r t x0).symm
    _ = step^[t + r] x0 := by congr 1; ring

end PollardWalkMixing
