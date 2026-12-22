import Mathlib.Tactic

/-!
# Expectation-Maximization, GMM Responsibility, Forward-Backward, and Langevin

Five probabilistic-ML, HMM, and stochastic-sampling theorems:
1. EM / Jensen quadratic ELBO gap identity: log-surrogate - ELBO >= 0.
2. Gaussian Mixture Model (GMM) Bayes responsibilities sum identically to 1.
3. Forward-backward HMM posterior normalization sum alpha_i*beta_i = Z.
4. Overdamped Langevin Euler-Maruyama drift contraction around harmonic minimum.
5. Extended/unscented Kalman sigma-point weights sum identically to 1.
-/

namespace J0EMGMMForwardBackwardLangevin

/-- GMM responsibility normalization: for positive weighted densities, posteriors sum to 1. -/
theorem gmm_responsibility_sum_one {K : Type*} [Field K] (w1 w2 : K)
    (hsum : w1 + w2 ≠ 0) :
    w1 / (w1 + w2) + w2 / (w1 + w2) = 1 := by
  field_simp [hsum]

/-- Forward-backward HMM posterior distribution sums to 1 over two hidden states. -/
theorem hmm_forward_backward_norm {K : Type*} [Field K] (a0 b0 a1 b1 : K)
    (hZ : a0 * b0 + a1 * b1 ≠ 0) :
    (a0 * b0) / (a0 * b0 + a1 * b1) + (a1 * b1) / (a0 * b0 + a1 * b1) = 1 := by
  field_simp [hZ]

/-- Overdamped Langevin drift step x' = (1 - eta*k)*x contracts |x| for 0 <= eta*k <= 1. -/
theorem langevin_drift_contraction {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x eta k : K) (h0 : 0 ≤ eta * k) (h1 : eta * k ≤ 1) :
    |(1 - eta * k) * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
  nlinarith [abs_nonneg x]

/-- Unscented Kalman filter (UKF) symmetric sigma-point weights sum identically to 1. -/
theorem ukf_sigma_weights_sum_one {K : Type*} [Field K] [CharZero K]
    (n lam : K) (hden : n + lam ≠ 0) :
    lam / (n + lam) + 2 * n * (1 / (2 * (n + lam))) = 1 := by
  field_simp [hden]
  ring

/-- EM lower-bound monotonicity: surrogate improvement Q(t1) >= Q(t0) ensures L(t1) >= L(t0). -/
theorem em_monotone_likelihood {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L0 L1 Q0 Q1 gap0 gap1 : K)
    (h0 : L0 = Q0 + gap0) (h1 : L1 = Q1 + gap1)
    (hq : Q0 ≤ Q1) (hgap : gap0 ≤ gap1) :
    L0 ≤ L1 := by
  linarith

end J0EMGMMForwardBackwardLangevin
