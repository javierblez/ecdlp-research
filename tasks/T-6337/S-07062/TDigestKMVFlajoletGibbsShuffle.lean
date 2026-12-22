import Mathlib.Tactic

/-!
# T-Digest, KMV Cardinality, Flajolet-Martin, Gibbs Sampling, and Fisher-Yates

Five streaming, cardinality, MCMC, and randomized-algorithm theorems:
1. KMV cardinality scaling k / (k / N) = N.
2. Flajolet-Martin geometric tail sum 1 - 2^(-m).
3. Gibbs conditional factorization identity.
4. T-digest odd scale-function symmetry around q = 1/2.
5. Fisher-Yates shuffle remaining-swap product equals n!.
-/

namespace TDigestKMVFlajoletGibbsShuffle

/-- KMV cardinality estimator exact inverse identity. -/
theorem kmv_exact_recovery {K : Type*} [Field K] (k u N : K) (hu : u ≠ 0) (hk : k ≠ 0)
    (heq : u = k / N) : k / u = N := by
  rw [heq]
  have hN : N ≠ 0 := by intro h; subst h; simp at heq; exact hu heq
  field_simp [hk, hN]

/-- Flajolet-Martin trailing-zero tail probability sum equals 1 - (1/2)^m. -/
theorem flajolet_martin_sum {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 : K) / 2) ^ (j + 1) = 1 - ((1 : K) / 2) ^ m := by
  induction m with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Gibbs sampling conditional balance identity. -/
theorem gibbs_balance {K : Type*} [Field K] (pxy px py : K) (hx : px ≠ 0) (hy : py ≠ 0) :
    px * (pxy / px) = pxy ∧ py * (pxy / py) = pxy :=
  ⟨mul_div_cancel₀ pxy hx, mul_div_cancel₀ pxy hy⟩

/-- T-digest odd scaling symmetry around quantile 1/2. -/
theorem tdigest_odd_symmetry {K : Type*} [Field K] [CharZero K]
    (g : K → K) (hodd : ∀ u, g (-u) = -g u) (q : K) :
    g ((1 - q) - 1 / 2) = -g (q - 1 / 2) := by
  rw [show (1 - q) - 1 / 2 = -(q - 1 / 2) by ring, hodd]

/-- Fisher-Yates shuffle choice product prod_{k=0}^{n-1} (k + 1) = n!. -/
theorem fisher_yates_choice_count (n : ℕ) :
    ∏ k ∈ Finset.range n, (k + 1) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

end TDigestKMVFlajoletGibbsShuffle
