import Mathlib.Tactic

/-!
# Antithetic Variates, Control Variates, Importance Sampling, Box-Muller, and Sattolo

Five Monte-Carlo and randomized-algorithm theorems:
1. Antithetic variance reduction when Cov(X, X') <= 0.
2. Optimal control variate c* = Cov / Var(Y) global minimum.
3. Discrete importance sampling zero-bias identity.
4. Box-Muller polar rotation squared radius invariance.
5. Sattolo cyclic-permutation count n * (n - 1)! = n!.
-/

namespace AntitheticControlBoxMullerSattolo

/-- Antithetic variates reduce variance when correlation is nonpositive. -/
theorem antithetic_var_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v cov : K) (hcov : cov ≤ 0) : (v + v + 2 * cov) / 4 ≤ v / 2 := by
  linarith

/-- Optimal control variate coefficient minimizes residual variance globally. -/
theorem control_variate_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (vX vY cov c : K) (hvY : 0 < vY) :
    (vX - 2 * c * cov + c ^ 2 * vY) -
      (vX - 2 * (cov / vY) * cov + (cov / vY) ^ 2 * vY) =
      vY * (c - cov / vY) ^ 2 ∧
    vX - 2 * (cov / vY) * cov + (cov / vY) ^ 2 * vY = vX - cov ^ 2 / vY := by
  exact ⟨by field_simp [hvY.ne']; ring, by field_simp [hvY.ne']; ring⟩

/-- Discrete importance sampling exact expectation recovery. -/
theorem importance_sampling_id {K : Type*} [Field K] {n : ℕ}
    (p q f : Fin n → K) (hq : ∀ i, q i ≠ 0) :
    ∑ i : Fin n, q i * ((p i / q i) * f i) = ∑ i : Fin n, p i * f i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hq i]

/-- Box-Muller polar rotation preserves squared radius. -/
theorem box_muller_radius {K : Type*} [CommRing K] (r c s : K) (hu : c ^ 2 + s ^ 2 = 1) :
    (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * hu

/-- Sattolo single-cycle count identity n * (n - 1)! = n!. -/
theorem sattolo_count (n : ℕ) (hn : 1 ≤ n) :
    n * Nat.factorial (n - 1) = Nat.factorial n := by
  cases n with
  | zero => omega
  | succ m => exact (Nat.factorial_succ m).symm

end AntitheticControlBoxMullerSattolo
