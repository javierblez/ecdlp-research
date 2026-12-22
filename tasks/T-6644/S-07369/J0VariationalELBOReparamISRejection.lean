import Mathlib.Tactic

/-!
# Variational Bayes, ELBO, Reparameterization Trick, Importance & Rejection Sampling

Five probabilistic-inference and Monte Carlo theorems:
1. ELBO decomposition identity: log p(x) = ELBO + KL, so KL >= 0 implies ELBO <= log p(x).
2. Variational gap reduction: raising ELBO strictly lowers KL divergence by the exact same amount.
3. Reparameterization affine transform mu + sigma * eps preserves linear scaling and shift.
4. Importance sampling unbiasedness identity: sum p_i * f_i = sum q_i * (p_i / q_i) * f_i.
5. Rejection sampling acceptance ratio p / (M * q) lies in [0, 1] when p <= M * q.
-/

namespace J0VariationalELBOReparamISRejection

/-- ELBO lower bound identity: logPx = elbo + kl with kl >= 0 gives elbo <= logPx and exact gap. -/
theorem elbo_le_log_evidence {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (logPx elbo kl : K) (hdecomp : logPx = elbo + kl) (hkl : 0 ≤ kl) :
    elbo ≤ logPx ∧ logPx - elbo = kl :=
  ⟨by linarith, by linarith⟩

/-- Variational Bayes monotonicity: improving ELBO strictly reduces KL divergence equally. -/
theorem variational_bayes_kl_drop {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (logPx e1 e2 : K) (hlt : e1 < e2) :
    logPx - e2 < logPx - e1 ∧ (logPx - e1) - (logPx - e2) = e2 - e1 :=
  ⟨by linarith, by ring⟩

/-- Reparameterization trick z = mu + sigma * eps centers back to eps and scales linearly. -/
theorem reparameterization_invert {K : Type*} [Field K] (mu sigma eps : K) (hs : sigma ≠ 0) :
    ((mu + sigma * eps) - mu) / sigma = eps := by
  field_simp [hs]
  ring

/-- Importance sampling exact weight identity: sum p_i * f_i = sum q_i * ((p_i / q_i) * f_i). -/
theorem importance_sampling_identity {ι K : Type*} [Field K]
    (s : Finset ι) (p q f : ι → K) (hq : ∀ i ∈ s, q i ≠ 0) :
    ∑ i ∈ s, q i * ((p i / q i) * f i) = ∑ i ∈ s, p i * f i := by
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hq i hi]

/-- Rejection sampling acceptance probability p / (M * q) stays inside [0, 1] when 0 <= p <= M*q. -/
theorem rejection_sampling_accept_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q M : K) (hp : 0 ≤ p) (hM : 0 < M) (hq : 0 < q)
    (hdom : p ≤ M * q) :
    0 ≤ p / (M * q) ∧ p / (M * q) ≤ 1 := by
  have hd : 0 < M * q := mul_pos hM hq
  exact ⟨div_nonneg hp hd.le, (div_le_one hd).mpr hdom⟩

end J0VariationalELBOReparamISRejection
