import Mathlib.Tactic

/-!
# Alias Method, Radix Trie, HMC Leapfrog, Particle Filter, and Quotient Filter

Five sampling, string-indexing, MCMC, and probabilistic-filter theorems:
1. Walker alias method normalized probability sum = n.
2. Binary radix-trie depth-h leaf capacity monotonicity.
3. HMC leapfrog harmonic-oscillator symplectic matrix det = 1.
4. Particle-filter 2-particle effective sample size ESS in [1, 2].
5. Quotient-filter false-positive rate halving per extra fingerprint bit.
-/

namespace AliasTrieHMCParticleQuotient

/-- Alias method scaled probability mass sums identically to n. -/
theorem alias_bucket_sum {K : Type*} [Field K] (n : ℕ) (p : Fin n → K)
    (hsum : ∑ i : Fin n, p i = 1) :
    ∑ i : Fin n, (n : K) * p i = (n : K) := by
  rw [← Finset.mul_sum, hsum, mul_one]

/-- Binary radix trie capacity monotonicity and doubling per depth level. -/
theorem radix_trie_capacity (h1 h2 : ℕ) (hle : h1 ≤ h2) :
    2 ^ h1 ≤ 2 ^ h2 ∧ 2 ^ (h1 + 1) = 2 * 2 ^ h1 :=
  ⟨Nat.pow_le_pow_right (by omega) hle, by rw [pow_succ]; ring⟩

/-- HMC leapfrog matrix for harmonic oscillator is strictly symplectic (det = 1). -/
theorem hmc_leapfrog_det_one {K : Type*} [Field K] [CharZero K] (e : K) :
    Matrix.det (!![1 - e ^ 2 / 2, e; -e + e ^ 3 / 4, 1 - e ^ 2 / 2] : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Particle-filter 2-weight ESS = 1 / (w1^2 + w2^2) lies strictly in [1, 2]. -/
theorem particle_filter_ess_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 : K) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hsum : w1 + w2 = 1) :
    1 / 2 ≤ w1 ^ 2 + w2 ^ 2 ∧ w1 ^ 2 + w2 ^ 2 ≤ 1 ∧
    1 ≤ 1 / (w1 ^ 2 + w2 ^ 2) ∧ 1 / (w1 ^ 2 + w2 ^ 2) ≤ 2 := by
  have hlo : (1 : K) / 2 ≤ w1 ^ 2 + w2 ^ 2 := by
    have : 2 * (w1 ^ 2 + w2 ^ 2) - (w1 + w2) ^ 2 = (w1 - w2) ^ 2 := by ring
    rw [hsum] at this; nlinarith [sq_nonneg (w1 - w2)]
  have hhi : w1 ^ 2 + w2 ^ 2 ≤ 1 := by
    have : (w1 + w2) ^ 2 = w1 ^ 2 + w2 ^ 2 + 2 * w1 * w2 := by ring
    rw [hsum] at this; nlinarith
  have hp : 0 < w1 ^ 2 + w2 ^ 2 := by linarith
  refine ⟨hlo, hhi, (one_le_div hp).mpr hhi, ?_⟩
  rw [div_le_iff₀ hp]; linarith

/-- Quotient-filter false-positive rate halves per additional fingerprint bit. -/
theorem quotient_filter_fpr_halve {K : Type*} [Field K] [CharZero K] (f : ℕ) :
    (1 : K) / 2 ^ (f + 1) = ((1 : K) / 2 ^ f) / 2 := by
  have hne : (2 : K) ^ f ≠ 0 := pow_ne_zero f (by norm_num)
  rw [pow_succ]; field_simp [hne]

end AliasTrieHMCParticleQuotient
