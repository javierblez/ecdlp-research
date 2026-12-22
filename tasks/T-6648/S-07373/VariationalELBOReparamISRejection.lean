import Mathlib.Tactic

/-!
# Variational Bayes, ELBO, Reparameterization Trick, Importance & Rejection Sampling

Five probabilistic-inference and Monte Carlo theorems:
1. ELBO <= log evidence and exact KL gap.
2. Raising ELBO lowers KL divergence identically.
3. Reparameterization affine inverse.
4. Importance sampling unbiased reweighting identity.
5. Rejection sampling acceptance ratio in [0, 1].
-/

namespace VariationalELBOReparamISRejection

theorem elbo_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (logPx elbo kl : K) (hdecomp : logPx = elbo + kl) (hkl : 0 ≤ kl) :
    elbo ≤ logPx ∧ logPx - elbo = kl :=
  ⟨by linarith, by linarith⟩

theorem vb_kl_decrease {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (logPx e1 e2 : K) (hlt : e1 < e2) :
    logPx - e2 < logPx - e1 ∧ (logPx - e1) - (logPx - e2) = e2 - e1 :=
  ⟨by linarith, by ring⟩

theorem reparam_affine_inv {K : Type*} [Field K] (mu sigma eps : K) (hs : sigma ≠ 0) :
    ((mu + sigma * eps) - mu) / sigma = eps := by
  field_simp [hs]; ring

theorem importance_weight_id {ι K : Type*} [Field K]
    (s : Finset ι) (p q f : ι → K) (hq : ∀ i ∈ s, q i ≠ 0) :
    ∑ i ∈ s, q i * ((p i / q i) * f i) = ∑ i ∈ s, p i * f i := by
  apply Finset.sum_congr rfl; intro i hi; field_simp [hq i hi]

theorem rejection_accept_range {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q M : K) (hp : 0 ≤ p) (hM : 0 < M) (hq : 0 < q)
    (hdom : p ≤ M * q) :
    0 ≤ p / (M * q) ∧ p / (M * q) ≤ 1 :=
  ⟨div_nonneg hp (mul_pos hM hq).le, (div_le_one (mul_pos hM hq)).mpr hdom⟩

end VariationalELBOReparamISRejection
