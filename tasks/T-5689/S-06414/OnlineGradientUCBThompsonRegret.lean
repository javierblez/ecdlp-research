import Mathlib.Tactic

/-!
# Online Gradient Descent, UCB1, Exp3, Multi-Armed Bandits, and Rademacher

Formalizes exact regret and unbiasedness bounds in online learning and bandits:
Zinkevich's online gradient descent (OGD) telescoping regret bound, the UCB1
confidence-width gap bound, Exp3 importance-weighted loss unbiasedness and
variance, multi-armed bandit pseudo-regret decomposition, and Rademacher range.
-/

/-- Zinkevich Online Gradient Descent (OGD) telescoping regret bound:
    for ANY sequence of iterates `x : ℕ → K` with `x (t + 1) = x t - η * g t`
    (`η > 0`) and comparator `u`, exact telescoping yields
    `∑_{t < T} g_t * (x_t - u) = ((x 0 - u)^2 - (x T - u)^2) / (2 * η) + (η / 2) * ∑_{t < T} g_t^2`,
    hence `∑ g_t * (x_t - u) ≤ (x 0 - u)^2 / (2 * η) + (η / 2) * ∑ g_t^2`! -/
theorem online_gradient_descent_regret {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x g : ℕ → K) (u η : K) (hη : 0 < η)
    (hupd : ∀ t : ℕ, x (t + 1) = x t - η * g t) (T : ℕ) :
    (∑ t ∈ Finset.range T, g t * (x t - u)) ≤
      (x 0 - u) ^ 2 / (2 * η) + η / 2 * (∑ t ∈ Finset.range T, (g t) ^ 2) := by
  have h2η : 0 < 2 * η := by linarith
  have h2η0 : 2 * η ≠ 0 := ne_of_gt h2η
  have heq : (∑ t ∈ Finset.range T, g t * (x t - u)) =
      ((x 0 - u) ^ 2 - (x T - u) ^ 2) / (2 * η) +
      η / 2 * (∑ t ∈ Finset.range T, (g t) ^ 2) := by
    induction T with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hupd r]
      field_simp [h2η0]
      ring
  rw [heq]
  have hnn : 0 ≤ (x T - u) ^ 2 / (2 * η) := div_nonneg (sq_nonneg _) (le_of_lt h2η)
  have hsplit : ((x 0 - u) ^ 2 - (x T - u) ^ 2) / (2 * η) =
      (x 0 - u) ^ 2 / (2 * η) - (x T - u) ^ 2 / (2 * η) := sub_div _ _ _
  linarith

/-- UCB1 confidence-radius suboptimality gap bound:
    if `|μhat - μ| ≤ r` and the bandit algorithm selects arm `a` over optimal arm `*`
    (`μhat* + r* ≤ μhat + r` while `μ* ≤ μhat* + r*`), then `μ* - μ ≤ 2 * r`! -/
theorem ucb1_confidence_gap_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (μ μs μhat μhats r rs : K)
    (hconf : μ ≤ μhat + r) (hconf_s : μs ≤ μhats + rs)
    (hpick : μhats + rs ≤ μhat + r) (hlc : μhat - μ ≤ r) :
    μs - μ ≤ 2 * r := by
  linarith

/-- Exp3 importance-weighted loss estimator unbiasedness and exact second moment:
    for arm probability `p > 0` (`p ≤ 1`) and loss `l`, `l_tilde = l / p` satisfies
    `p * (l / p) = l` and `p * (l / p)^2 = l^2 / p` (with `l^2 ≤ l^2 / p`). -/
theorem exp3_importance_weighted_unbiased {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p l : K) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (l / p) = l ∧
    p * (l / p) ^ 2 = l ^ 2 / p ∧
    l ^ 2 ≤ l ^ 2 / p := by
  have hpne : p ≠ 0 := ne_of_gt hp0
  refine ⟨mul_div_cancel₀ l hpne, by field_simp [hpne], ?_⟩
  rw [le_div_iff₀ hp0]
  nlinarith [sq_nonneg l]

/-- Multi-armed bandit pseudo-regret linearity across arms `a ∈ Fin k`. -/
theorem bandit_pseudo_regret_decomp {k : ℕ} (μs : ℚ) (μ : Fin k → ℚ) (N : Fin k → ℚ) :
    (∑ a : Fin k, N a * (μs - μ a)) = μs * (∑ a : Fin k, N a) - ∑ a : Fin k, N a * μ a := by
  have ht : ∀ a : Fin k, N a * (μs - μ a) = μs * N a - N a * μ a := fun a => by ring
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Empirical Rademacher complexity bounded-difference sensitivity:
    changing one sample `(x_i ↦ x_i')` with `|loss| ≤ 1` shifts the empirical mean
    by at most `2 / n`. -/
theorem rademacher_sample_sensitivity {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (n : ℕ) (hn : 1 ≤ n)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(a - b) / (n : K)| ≤ 2 / (n : K) := by
  have hn_pos : (0 : K) < (n : K) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [abs_div, abs_of_pos hn_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
  have htri : |a - b| ≤ |a| + |b| := abs_sub a b
  linarith
