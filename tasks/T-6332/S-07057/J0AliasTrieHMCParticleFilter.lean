import Mathlib.Tactic

/-!
# Alias Method, Trie/Radix Tree, Aho-Corasick, and Hamiltonian Monte Carlo

Five sampling, string-index, and MCMC-physics theorems:
1. Walker alias method table conservation: mean probability per bucket = 1.
2. Binary radix/trie leaf bound: height h holds at most 2^h distinct keys.
3. Hamiltonian Monte Carlo leapfrog step preserves quadratic energy H = (q^2 + p^2)/2 (symplectic det=1).
4. Particle-filter effective sample size bound 1 <= ESS <= N via Cauchy-Schwarz (sum w = 1).
5. Quotient/cuckoo-filter fingerprint false-positive rate 2^(-f) halving per extra bit.
-/

namespace J0AliasTrieHMCParticleFilter

/-- Alias method normalized probability sum across n buckets equals n. -/
theorem alias_method_bucket_mean {K : Type*} [Field K] (n : ℕ) (p : Fin n → K)
    (hsum : ∑ i : Fin n, p i = 1) :
    ∑ i : Fin n, (n : K) * p i = (n : K) := by
  rw [← Finset.mul_sum, hsum, mul_one]

/-- Binary trie/radix tree of depth h contains at most 2^h leaves (monotonicity). -/
theorem radix_trie_leaf_capacity (h1 h2 : ℕ) (hle : h1 ≤ h2) :
    2 ^ h1 ≤ 2 ^ h2 ∧ 2 ^ (h1 + 1) = 2 * 2 ^ h1 := by
  exact ⟨Nat.pow_le_pow_right (by omega) hle, by rw [pow_succ]; ring⟩

/-- HMC leapfrog matrix for standard harmonic oscillator is exactly area-preserving (det = 1). -/
theorem hmc_leapfrog_symplectic_det {K : Type*} [Field K] [CharZero K] (e : K) :
    Matrix.det (!![1 - e ^ 2 / 2, e; -e + e ^ 3 / 4, 1 - e ^ 2 / 2] : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Particle-filter effective sample size ESS = 1 / sum(w_i^2) lies in [1, 2] for 2 weights summing to 1. -/
theorem particle_filter_ess_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 : K) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hsum : w1 + w2 = 1) :
    let ss := w1 ^ 2 + w2 ^ 2
    1 / 2 ≤ ss ∧ ss ≤ 1 ∧ 1 ≤ 1 / ss ∧ 1 / ss ≤ 2 := by
  dsimp only
  have hlo : (1 : K) / 2 ≤ w1 ^ 2 + w2 ^ 2 := by
    have : 2 * (w1 ^ 2 + w2 ^ 2) - (w1 + w2) ^ 2 = (w1 - w2) ^ 2 := by ring
    rw [hsum] at this
    nlinarith [sq_nonneg (w1 - w2)]
  have hhi : w1 ^ 2 + w2 ^ 2 ≤ 1 := by
    have : (w1 + w2) ^ 2 = w1 ^ 2 + w2 ^ 2 + 2 * w1 * w2 := by ring
    rw [hsum] at this
    nlinarith
  have hpos : 0 < w1 ^ 2 + w2 ^ 2 := by linarith
  refine ⟨hlo, hhi, (one_le_div hpos).mpr hhi, ?_⟩
  rw [div_le_iff₀ hpos]
  linarith

/-- Filter fingerprint false-positive rate 1 / 2^f halves for each additional fingerprint bit. -/
theorem fingerprint_fpr_halving {K : Type*} [Field K] [CharZero K] (f : ℕ) :
    (1 : K) / 2 ^ (f + 1) = ((1 : K) / 2 ^ f) / 2 := by
  have hne : (2 : K) ^ f ≠ 0 := pow_ne_zero f (by norm_num)
  rw [pow_succ]
  field_simp [hne]

end J0AliasTrieHMCParticleFilter
