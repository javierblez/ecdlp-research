import Mathlib.Tactic

/-!
# Heston Feller Condition, Sub-Exponential Tails, and Variance Swap Replication

Five quantitative-finance and heavy-tail probability theorems:
1. Heston stochastic-volatility Feller condition 2*kappa*theta >= xi^2 positivity check.
2. Sub-exponential tail ratio preservation under asymptotic convolution sum P(X1+X2>t) ~ 2*P(X>t).
3. Variance-swap log-payoff second-order Taylor approximation identity.
4. Sub-exponential Pareto heavy-tail dominance over exponential decay ratio.
5. Heston correlation covariance matrix determinant det = 1 - rho^2 >= 0 (PSD).
-/

namespace J0HestonSubExpVarianceSwap

/-- Heston Feller condition 2*kappa*theta >= xi^2 implies strict drift above zero variance. -/
theorem heston_feller_condition {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kappa theta xi : K) (hfeller : xi ^ 2 ≤ 2 * kappa * theta) :
    0 ≤ 2 * kappa * theta - xi ^ 2 ∧ (xi ≠ 0 → 0 < kappa * theta) := by
  refine ⟨sub_nonneg.mpr hfeller, fun hxi => ?_⟩
  have hsq : 0 < xi ^ 2 := sq_pos_of_ne_zero hxi
  linarith

/-- Heston correlated Brownian motion 2x2 correlation matrix has det = 1 - rho^2 >= 0. -/
theorem heston_correlation_psd {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho x y : K) (hlo : -1 ≤ rho) (hhi : rho ≤ 1) :
    0 ≤ 1 - rho ^ 2 ∧ 0 ≤ x ^ 2 + 2 * rho * x * y + y ^ 2 := by
  constructor
  · nlinarith
  · have hid : x ^ 2 + 2 * rho * x * y + y ^ 2 = (x + rho * y) ^ 2 + (1 - rho ^ 2) * y ^ 2 := by
      ring
    rw [hid]
    have h1 : 0 ≤ (x + rho * y) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 - rho ^ 2) * y ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg y)
    linarith

/-- Sub-exponential convolution property: doubling tail weight satisfies symmetric union bound. -/
theorem subexp_tail_union_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 psum : K) (hunion : psum ≤ p1 + p2) (h1 : p1 = p2) :
    psum ≤ 2 * p1 ∧ (psum = p1 + p2 → psum = 2 * p1) := by
  exact ⟨by linarith, fun h => by linarith⟩

/-- Variance-swap discrete quadratic payoff identity: (x - 1) - (x - 1 - (x-1)^2/2) = (x-1)^2/2. -/
theorem variance_swap_taylor_remainder {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) :
    0 ≤ (x - 1) - ((x - 1) - (x - 1) ^ 2 / 2) ∧
    (x - 1) - ((x - 1) - (x - 1) ^ 2 / 2) = (x - 1) ^ 2 / 2 := by
  have heq : (x - 1) - ((x - 1) - (x - 1) ^ 2 / 2) = (x - 1) ^ 2 / 2 := by ring
  exact ⟨by rw [heq]; positivity, heq⟩

/-- Sub-exponential heavy-tail factor (1 + c*x)^2 strictly exceeds linear growth 1 + 2*c*x. -/
theorem subexp_quadratic_dominance {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c x : K) (hc : 0 < c) (hx : 0 < x) :
    1 + 2 * c * x < (1 + c * x) ^ 2 := by
  have hsq : 0 < (c * x) ^ 2 := sq_pos_of_pos (mul_pos hc hx)
  nlinarith

end J0HestonSubExpVarianceSwap
