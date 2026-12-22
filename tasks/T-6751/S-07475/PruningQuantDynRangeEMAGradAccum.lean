import Mathlib.Tactic

/-!
# Pruning Sparsity, Quantization Error, Dynamic Range, EMA Weights, and Grad Accumulation

Five model-compression and optimization-engineering theorems:
1. Pruning sparsity bounds and complement = 1.
2. Uniform quantization squared-error bound <= s^2 / 4.
3. Dynamic range max(|lo|, |hi|) bounds |x| on [lo, hi].
4. EMA / SWA weight convex bounds.
5. Gradient accumulation exactness.
-/

namespace PruningQuantDynRangeEMAGradAccum

theorem pruning_sparsity_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k n : K) (hk0 : 0 ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    0 ≤ (n - k) / n ∧ (n - k) / n ≤ 1 ∧ (n - k) / n + k / n = 1 :=
  ⟨div_nonneg (by linarith) hn.le, (div_le_one hn).mpr (by linarith),
    by field_simp [hn.ne']; ring⟩

theorem quant_sq_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x q s : K) (hs : 0 ≤ s) (herr : |x - q| ≤ s / 2) :
    (x - q) ^ 2 ≤ s ^ 2 / 4 := by
  have := abs_le.mp herr; nlinarith

theorem dyn_range_abs {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lo hi x : K) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x| ≤ max |lo| |hi| := by
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp (le_max_left |lo| |hi|)).1, neg_abs_le lo],
    by linarith [(abs_le.mp (le_max_right |lo| |hi|)).2, le_abs_self hi]⟩

theorem ema_weight_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta w theta : K) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    min w theta ≤ beta * w + (1 - beta) * theta ∧
      beta * w + (1 - beta) * theta ≤ max w theta :=
  ⟨by nlinarith [min_le_left w theta, min_le_right w theta],
    by nlinarith [le_max_left w theta, le_max_right w theta]⟩

theorem grad_accum_eq {ι K : Type*} [Field K]
    (s : Finset ι) (g : ι → K) (k m : K) (hk : k ≠ 0) (hm : m ≠ 0) :
    (∑ i ∈ s, g i / m) / k = (∑ i ∈ s, g i) / (k * m) := by
  rw [← Finset.sum_div]; field_simp [hk, hm]

end PruningQuantDynRangeEMAGradAccum
