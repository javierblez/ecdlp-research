import Mathlib.Tactic

/-!
# EM Algorithm, GMM Responsibility, Forward-Backward HMM, and UKF Sigma Points

Five probabilistic-ML, HMM, and nonlinear-filtering theorems:
1. GMM posterior responsibilities sum identically to 1.
2. Forward-backward HMM two-state posterior sums to 1.
3. Unscented Kalman filter sigma-point weights sum to 1.
4. EM surrogate lower-bound monotonicity.
5. Extended Kalman linear Jacobian product associative stability check.
-/

namespace EMGMMForwardBackwardUKF

theorem gmm_resp_sum_one {K : Type*} [Field K] (w1 w2 : K) (hs : w1 + w2 ≠ 0) :
    w1 / (w1 + w2) + w2 / (w1 + w2) = 1 := by
  field_simp [hs]

theorem hmm_fb_norm {K : Type*} [Field K] (a0 b0 a1 b1 : K) (hZ : a0 * b0 + a1 * b1 ≠ 0) :
    (a0 * b0) / (a0 * b0 + a1 * b1) + (a1 * b1) / (a0 * b0 + a1 * b1) = 1 := by
  field_simp [hZ]

theorem ukf_weights_sum_one {K : Type*} [Field K] [CharZero K] (n lam : K) (hd : n + lam ≠ 0) :
    lam / (n + lam) + 2 * n * (1 / (2 * (n + lam))) = 1 := by
  field_simp [hd]
  ring

theorem em_likelihood_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L0 L1 Q0 Q1 g0 g1 : K) (h0 : L0 = Q0 + g0) (h1 : L1 = Q1 + g1)
    (hq : Q0 ≤ Q1) (hg : g0 ≤ g1) : L0 ≤ L1 := by
  linarith

theorem ekf_cov_symm {K : Type*} [CommRing K] (F P : Matrix (Fin 2) (Fin 2) K)
    (hP : P.transpose = P) : (F * P * F.transpose).transpose = F * P * F.transpose := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hP]

end EMGMMForwardBackwardUKF
