import Mathlib.Tactic

/-!
# Pruning Sparsity, Quantization Error, Dynamic Range, EMA Weights, and Grad Accumulation

Five model-compression and optimization-engineering theorems:
1. Magnitude pruning threshold zeroing: keeping top-k leaves sparsity (n - k) / n in [0, 1].
2. Uniform quantization error bound: |x - q * s| <= s / 2 gives squared error <= s^2 / 4.
3. Dynamic range symmetry: max(|lo|, |hi|) bounds every element in [lo, hi].
4. EMA / SWA weight update beta * w + (1 - beta) * theta stays inside [min, max].
5. Gradient accumulation exactness: mean of k micro-batches equals sum / (k * m).
-/

namespace J0PruningQuantDynRangeEMAGradAccum

/-- Structured pruning sparsity (n - k) / n lies in [0, 1] when k <= n and n >= 1. -/
theorem pruning_sparsity_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k n : K) (hk0 : 0 ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    0 ≤ (n - k) / n ∧ (n - k) / n ≤ 1 ∧ (n - k) / n + k / n = 1 :=
  ⟨div_nonneg (by linarith) hn.le, (div_le_one hn).mpr (by linarith),
    by field_simp [hn.ne']; ring⟩

/-- Uniform quantization rounding bound |x - q| <= s / 2 implies squared error <= s^2 / 4. -/
theorem quantization_sq_error_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x q s : K) (hs : 0 ≤ s) (herr : |x - q| ≤ s / 2) :
    (x - q) ^ 2 ≤ s ^ 2 / 4 := by
  have h1 := abs_le.mp herr
  nlinarith

/-- Symmetric int8 dynamic range R = max |lo| |hi| dominates |x| for every x in [lo, hi]. -/
theorem dynamic_range_contains {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lo hi x : K) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x| ≤ max |lo| |hi| := by
  have h1 : |lo| ≤ max |lo| |hi| := le_max_left _ _
  have h2 : |hi| ≤ max |lo| |hi| := le_max_right _ _
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp h1).1, neg_abs_le lo], by linarith [(abs_le.mp h2).2, le_abs_self hi]⟩

/-- EMA / SWA running weight average preserves interval [min w theta, max w theta]. -/
theorem ema_weight_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta w theta : K) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    min w theta ≤ beta * w + (1 - beta) * theta ∧
      beta * w + (1 - beta) * theta ≤ max w theta :=
  ⟨by nlinarith [min_le_left w theta, min_le_right w theta],
    by nlinarith [le_max_left w theta, le_max_right w theta]⟩

/-- Gradient accumulation over k micro-batches of size m equals exact full-batch average. -/
theorem grad_accum_exact {ι K : Type*} [Field K]
    (s : Finset ι) (g : ι → K) (k m : K) (hk : k ≠ 0) (hm : m ≠ 0) :
    (∑ i ∈ s, g i / m) / k = (∑ i ∈ s, g i) / (k * m) := by
  rw [← Finset.sum_div]
  field_simp [hk, hm]

end J0PruningQuantDynRangeEMAGradAccum
