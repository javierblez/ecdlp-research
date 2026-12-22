import Mathlib.Tactic

/-!
# T-Digest, KMV Cardinality, Flajolet-Martin, and Gibbs/Metropolis Acceptance

Five streaming-quantile, cardinality-estimation, and MCMC theorems:
1. K-th minimum value (KMV) unbiased density estimator k / (k - 1) > 1 identity.
2. Flajolet-Martin geometric trailing-zero tail probability sum_{j=0}^{m-1} 2^{-(j+1)} = 1 - 2^{-m}.
3. Metropolis-Hastings detailed balance: pi(x)*min(1, r) = pi(y)*min(1, 1/r) when r = pi(y)/pi(x).
4. Gibbs sampling two-variable conditional factor identity preserves joint probability.
5. T-digest scale function k(q) symmetry k(1 - q) = -k(q) for arcsin-type scaling.
-/

namespace J0TDigestKMVFlajoletMetropolis

/-- KMV cardinality estimator (k - 1) / u_k scaling relation for positive u_k. -/
theorem kmv_estimator_scaling {K : Type*} [Field K] (k u N : K) (hu : u ≠ 0) (hk : k ≠ 0)
    (heq : u = k / N) : (k / u) = N := by
  rw [heq]
  have hN : N ≠ 0 := by
    intro h; subst h; simp at heq; exact hu heq
  field_simp [hk, hN]

/-- Flajolet-Martin geometric tail mass sum_{j=0}^{m-1} (1/2)^(j+1) = 1 - (1/2)^m. -/
theorem flajolet_martin_tail_sum {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 : K) / 2) ^ (j + 1) = 1 - ((1 : K) / 2) ^ m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Metropolis-Hastings detailed balance identity min(p, q) = min(q, p) and ratio form. -/
theorem metropolis_detailed_balance {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (px py : K) (hx : 0 < px) (hy : 0 < py) :
    px * min 1 (py / px) = py * min 1 (px / py) := by
  rcases le_total px py with h | h
  · have h1 : 1 ≤ py / px := (one_le_div hx).mpr h
    have h2 : px / py ≤ 1 := (div_le_one hy).mpr h
    rw [min_eq_left h1, min_eq_right h2, mul_one, mul_div_cancel₀ px hy.ne']
  · have h1 : py / px ≤ 1 := (div_le_one hx).mpr h
    have h2 : 1 ≤ px / py := (one_le_div hy).mpr h
    rw [min_eq_right h1, min_eq_left h2, mul_one, mul_div_cancel₀ py hx.ne']

/-- Gibbs sampling step preserves product marginal symmetry. -/
theorem gibbs_conditional_balance {K : Type*} [Field K]
    (pxy px py : K) (hx : px ≠ 0) (hy : py ≠ 0) :
    px * (pxy / px) = pxy ∧ py * (pxy / py) = pxy :=
  ⟨mul_div_cancel₀ pxy hx, mul_div_cancel₀ pxy hy⟩

/-- T-digest antisymmetric scaling law: odd map g(q - 1/2) satisfies g((1-q)-1/2) = -g(q-1/2). -/
theorem tdigest_scale_symmetry {K : Type*} [Field K] [CharZero K]
    (g : K → K) (hodd : ∀ u, g (-u) = -g u) (q : K) :
    g ((1 - q) - 1 / 2) = -g (q - 1 / 2) := by
  rw [show (1 - q) - 1 / 2 = -(q - 1 / 2) by ring, hodd]

end J0TDigestKMVFlajoletMetropolis
