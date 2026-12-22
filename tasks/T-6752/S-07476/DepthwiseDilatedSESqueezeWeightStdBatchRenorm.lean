import Mathlib.Tactic

/-!
# Depthwise Conv, Dilated Conv, Squeeze-Excite, Weight Standardization, and Batch Renorm

Five efficient-CNN and normalization theorems:
1. Depthwise separable parameter savings <= 1.
2. Dilated convolution receptive field monotonicity.
3. Squeeze-and-Excitation non-expansiveness.
4. Weight standardization shift invariance.
5. Batch renormalization clamp bounds.
-/

namespace DepthwiseDilatedSESqueezeWeightStdBatchRenorm

theorem depthwise_savings {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N k2 : K) (hN : 2 ≤ N) (hk : 2 ≤ k2) :
    1 / N + 1 / k2 ≤ 1 := by
  linarith [div_le_div_of_nonneg_left one_pos.le (by norm_num : (0 : K) < 2) hN,
    div_le_div_of_nonneg_left one_pos.le (by norm_num : (0 : K) < 2) hk]

theorem dilated_rf_mono (k d1 d2 : ℕ) (hk : 2 ≤ k) (hlt : d1 < d2) :
    1 + d1 * (k - 1) < 1 + d2 * (k - 1) := by
  have : 1 ≤ k - 1 := by omega
  nlinarith

theorem se_nonexpansive {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (g x : K) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    |g * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg hg0]; nlinarith [abs_nonneg x]

theorem weight_std_inv {K : Type*} [CommRing K] (w mu c : K) :
    (w + c) - (mu + c) = w - mu := by
  ring

theorem batch_renorm_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r rmax : K) (hrmax : 1 ≤ rmax) :
    1 / rmax ≤ max (1 / rmax) (min rmax r) ∧ max (1 / rmax) (min rmax r) ≤ rmax :=
  ⟨le_max_left _ _, max_le ((div_le_iff₀ (by linarith)).mpr (by nlinarith)) (min_le_left _ _)⟩

end DepthwiseDilatedSESqueezeWeightStdBatchRenorm
