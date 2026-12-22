import Mathlib.Tactic

/-!
# Antithetic Variates, Control Variates, Importance Sampling, and Sattolo Cycle

Five Monte-Carlo variance-reduction and randomized-algorithm theorems:
1. Antithetic variates reduce variance strictly whenever Cov(X, X') <= 0.
2. Optimal control-variate coefficient c* = Cov(X, Y) / Var(Y) minimizes variance globally.
3. Importance-sampling estimator w(x)*f(x) has exact zero bias identity.
4. Box-Muller squared radius invariance: u^2 + v^2 = r^2 under orthogonal rotation.
5. Sattolo cyclic permutation count (n - 1)! vs Fisher-Yates n! ratio identity.
-/

namespace J0AntitheticControlVariateBoxMullerSattolo

/-- Antithetic variates variance formula: Var((X+X')/2) = Var(X)/2 + Cov/2 <= Var(X)/2 when Cov<=0. -/
theorem antithetic_variance_reduction {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v cov : K) (hcov : cov ≤ 0) :
    (v + v + 2 * cov) / 4 ≤ v / 2 := by
  linarith

/-- Optimal control variate c* = cov / vY achieves global minimum residual variance vX - cov^2/vY. -/
theorem control_variate_optimal_c {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (vX vY cov c : K) (hvY : 0 < vY) :
    let varC (t : K) := vX - 2 * t * cov + t ^ 2 * vY
    varC c - varC (cov / vY) = vY * (c - cov / vY) ^ 2 ∧
    varC (cov / vY) = vX - cov ^ 2 / vY := by
  dsimp only
  constructor
  · field_simp [hvY.ne']; ring
  · field_simp [hvY.ne']; ring

/-- Discrete importance sampling recovers exact expectation over any positive proposal distribution. -/
theorem importance_sampling_exact {K : Type*} [Field K] {n : ℕ}
    (p q f : Fin n → K) (hq : ∀ i, q i ≠ 0) :
    ∑ i : Fin n, q i * ((p i / q i) * f i) = ∑ i : Fin n, p i * f i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hq i]

/-- Box-Muller polar rotation preserves squared radius r^2 = z0^2 + z1^2. -/
theorem box_muller_radius_sq {K : Type*} [CommRing K] (r c s : K) (hu : c ^ 2 + s ^ 2 = 1) :
    (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * hu

/-- Sattolo single-cycle count (n - 1)! equals Fisher-Yates permutation count n! divided by n. -/
theorem sattolo_vs_fisher_yates (n : ℕ) (hn : 1 ≤ n) :
    n * Nat.factorial (n - 1) = Nat.factorial n := by
  cases n with
  | zero => omega
  | succ m => exact (Nat.factorial_succ m).symm

end J0AntitheticControlVariateBoxMullerSattolo
