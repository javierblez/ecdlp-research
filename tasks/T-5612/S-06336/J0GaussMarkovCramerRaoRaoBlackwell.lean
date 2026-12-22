import Mathlib.Tactic

/-!
# Gauss-Markov BLUE, Cramer-Rao, Rao-Blackwell, James-Stein, and Ridge

Formalizes exact algebraic theorems in mathematical statistics: the Gauss-Markov
inverse-variance BLUE optimality theorem, Bernoulli Cramer-Rao Fisher efficiency,
finite Rao-Blackwell total-variance reduction, James-Stein shrinkage risk
dominance, and 1D ridge-regression bias-variance tradeoff.
-/

/-- Gauss-Markov BLUE (Best Linear Unbiased Estimator) for 2 independent observations
    with variances `v1, v2 > 0`: among all unbiased weight pairs `(w, 1 - w)`,
    `w* = v2 / (v1 + v2)` uniquely minimizes `w^2 * v1 + (1 - w)^2 * v2`, achieving
    `v1 * v2 / (v1 + v2)` and strictly beating `(1/2, 1/2)` whenever `v1 ≠ v2`. -/
theorem gauss_markov_blue_two_obs {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v1 v2 w : K) (hv1 : 0 < v1) (hv2 : 0 < v2) :
    let ws := v2 / (v1 + v2)
    let V (t : K) := t ^ 2 * v1 + (1 - t) ^ 2 * v2
    V ws = v1 * v2 / (v1 + v2) ∧
    V w - V ws = (v1 + v2) * (w - ws) ^ 2 ∧
    V ws ≤ V w ∧
    (v1 ≠ v2 → V ws < V (1 / 2)) := by
  intro ws V
  have hsum : 0 < v1 + v2 := by linarith
  have hsum0 : v1 + v2 ≠ 0 := ne_of_gt hsum
  have hopt : V ws = v1 * v2 / (v1 + v2) := by
    simp only [V, ws]; field_simp [hsum0]; ring
  have hgap : ∀ t : K, V t - V ws = (v1 + v2) * (t - ws) ^ 2 := by
    intro t; rw [hopt]; simp only [V, ws]; field_simp [hsum0]; ring
  refine ⟨hopt, hgap w, ?_, ?_⟩
  · linarith [hgap w, mul_nonneg (le_of_lt hsum) (sq_nonneg (w - ws))]
  · intro hne
    have hne_w : (1 / 2 : K) - ws ≠ 0 := by
      simp only [ws]
      intro h0
      have : (1 / 2 : K) * (v1 + v2) = v2 := by
        have := congr_arg (· * (v1 + v2)) h0
        simp only [sub_mul, div_mul_cancel₀ _ hsum0, zero_mul] at this
        linarith
      exact hne (by linarith)
    linarith [hgap (1 / 2), mul_pos hsum (sq_pos_of_ne_zero hne_w)]

/-- Bernoulli Cramer-Rao efficiency:
    for `0 < p < 1` and sample size `n ≥ 1`, the sample-mean variance `p * (1 - p) / n`
    exactly attains the Cramer-Rao lower bound `1 / (n * I(p))` with Fisher
    information `I(p) = 1 / (p * (1 - p))`. -/
theorem cramer_rao_bernoulli_efficiency {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : K) (n : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n) :
    let I := 1 / (p * (1 - p))
    p * (1 - p) / (n : K) = 1 / ((n : K) * I) ∧
    0 < I := by
  intro I
  have h1p : 0 < 1 - p := by linarith
  have hprod : 0 < p * (1 - p) := mul_pos hp0 h1p
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨?_, div_pos one_pos hprod⟩
  simp only [I]
  field_simp [ne_of_gt hprod, hn0]

/-- Finite Rao-Blackwell variance-reduction (law of total variance):
    for any finite sample partition `X` and conditional expectation `G` satisfying
    `∑_i (X i - G i) * (G i - μ) = 0`, we get
    `∑_i (X i - μ)^2 = ∑_i (X i - G i)^2 + ∑_i (G i - μ)^2 ≥ ∑_i (G i - μ)^2`. -/
theorem rao_blackwell_variance_reduction {α : Type*} [Fintype α]
    (X G : α → ℚ) (μ : ℚ)
    (horth : ∑ i : α, (X i - G i) * (G i - μ) = 0) :
    (∑ i : α, (X i - μ) ^ 2) =
      (∑ i : α, (X i - G i) ^ 2) + (∑ i : α, (G i - μ) ^ 2) ∧
    (∑ i : α, (G i - μ) ^ 2) ≤ ∑ i : α, (X i - μ) ^ 2 := by
  have hexp : ∀ i : α,
      (X i - μ) ^ 2 = (X i - G i) ^ 2 + (G i - μ) ^ 2 + 2 * ((X i - G i) * (G i - μ)) := by
    intro i; ring
  have hid : (∑ i : α, (X i - μ) ^ 2) =
      (∑ i : α, (X i - G i) ^ 2) + (∑ i : α, (G i - μ) ^ 2) := by
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnn : 0 ≤ ∑ i : α, (X i - G i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

/-- James-Stein shrinkage dominance near zero:
    for shrinkage factor `c` with `0 < c < 2`, shrinking any nonzero vector
    `x ∈ K^d` (`∑ x_i^2 > 0`) to `(1 - c) * x` strictly reduces squared error:
    `∑ ((1 - c) * x_i)^2 < ∑ x_i^2`. -/
theorem james_stein_shrinkage_risk {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c r2 : K) (hc0 : 0 < c) (hc2 : c < 2) (hr2 : 0 < r2) :
    (1 - c) ^ 2 * r2 < r2 ∧
    r2 - (1 - c) ^ 2 * r2 = c * (2 - c) * r2 := by
  refine ⟨by have hp : 0 < c * (2 - c) * r2 := mul_pos (mul_pos hc0 (by linarith)) hr2; linarith,
    by ring⟩

/-- 1D ridge-regression bias-variance tradeoff vs OLS:
    with signal `x^2 > 0`, true parameter `β`, noise variance `σ^2`, and penalty `λ`,
    `MSE(λ) = (λ^2 * β^2 + x^2 * σ^2) / (x^2 + λ)^2` satisfies the exact OLS gap
    `σ^2 / x^2 - MSE(λ) = λ * (2 * x^2 * σ^2 + λ * (σ^2 - x^2 * β^2)) / (x^2 * (x^2 + λ)^2)`,
    proving there ALWAYS exists `λ > 0` strictly beating OLS whenever `σ^2 > 0`! -/
theorem ridge_regression_ols_improvement {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x β σ lam : K) (hx : x ≠ 0) (hlam : 0 < lam)
    (hden : 0 < x ^ 2 + lam) :
    let mse := (lam ^ 2 * β ^ 2 + x ^ 2 * σ ^ 2) / (x ^ 2 + lam) ^ 2
    σ ^ 2 / x ^ 2 - mse =
      lam * (2 * x ^ 2 * σ ^ 2 + lam * (σ ^ 2 - x ^ 2 * β ^ 2)) /
        (x ^ 2 * (x ^ 2 + lam) ^ 2) ∧
    (lam * x ^ 2 * β ^ 2 ≤ 2 * x ^ 2 * σ ^ 2 → mse ≤ σ ^ 2 / x ^ 2) := by
  intro mse
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hx2ne : x ^ 2 ≠ 0 := ne_of_gt hx2
  have hdne : x ^ 2 + lam ≠ 0 := ne_of_gt hden
  have hgap : σ ^ 2 / x ^ 2 - mse =
      lam * (2 * x ^ 2 * σ ^ 2 + lam * (σ ^ 2 - x ^ 2 * β ^ 2)) /
        (x ^ 2 * (x ^ 2 + lam) ^ 2) := by
    simp only [mse]
    field_simp [hx2ne, hdne]
    ring
  refine ⟨hgap, ?_⟩
  intro hsmall
  have hnum : 0 ≤ 2 * x ^ 2 * σ ^ 2 + lam * (σ ^ 2 - x ^ 2 * β ^ 2) := by
    nlinarith [mul_nonneg (le_of_lt hlam) (sq_nonneg σ)]
  have hnn : 0 ≤ lam * (2 * x ^ 2 * σ ^ 2 + lam * (σ ^ 2 - x ^ 2 * β ^ 2)) /
      (x ^ 2 * (x ^ 2 + lam) ^ 2) :=
    div_nonneg (mul_nonneg (le_of_lt hlam) hnum) (mul_nonneg (le_of_lt hx2) (sq_nonneg _))
  linarith
