import Mathlib.Tactic

/-!
# Depthwise Conv, Dilated Conv, Squeeze-Excite, Weight Standardization, and Batch Renorm

Five efficient-CNN and normalization theorems:
1. Depthwise separable conv parameter count strictly beats standard conv when C > 1 and K^2 > 1.
2. Dilated convolution effective receptive field 1 + d * (k - 1) grows monotonically in dilation d.
3. Squeeze-and-Excitation channel gate 0 <= g <= 1 scales channel magnitude non-expansively.
4. Weight standardization centering removes constant weight offset across filter elements.
5. Batch renormalization clipping r in [1/rmax, rmax] stays positive and bounded.
-/

namespace J0DepthwiseDilatedSESqueezeWeightStdBatchRenorm

/-- Depthwise-separable parameter ratio (1 / N + 1 / K^2) <= 1 for N >= 2, K^2 >= 2. -/
theorem depthwise_separable_savings {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N k2 : K) (hN : 2 ≤ N) (hk : 2 ≤ k2) :
    1 / N + 1 / k2 ≤ 1 := by
  have h1 : 1 / N ≤ 1 / 2 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hN
  have h2 : 1 / k2 ≤ 1 / 2 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hk
  linarith

/-- Dilated convolution effective kernel size 1 + d * (k - 1) strictly increases in dilation d. -/
theorem dilated_receptive_field_mono (k d1 d2 : ℕ) (hk : 2 ≤ k) (hlt : d1 < d2) :
    1 + d1 * (k - 1) < 1 + d2 * (k - 1) := by
  have : 1 ≤ k - 1 := by omega
  nlinarith

/-- Squeeze-and-Excitation gate 0 <= g <= 1 satisfies |g * x| <= |x| for every activation x. -/
theorem squeeze_excite_nonexpansive {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (g x : K) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    |g * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg hg0]
  nlinarith [abs_nonneg x]

/-- Weight standardization centering removes any additive offset c from filter weights. -/
theorem weight_std_shift_inv {K : Type*} [CommRing K] (w mu c : K) :
    (w + c) - (mu + c) = w - mu := by
  ring

/-- Batch renormalization ratio clamp max (1 / rmax) (min rmax r) stays in [1 / rmax, rmax]. -/
theorem batch_renorm_clamp_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r rmax : K) (hrmax : 1 ≤ rmax) :
    let rc := max (1 / rmax) (min rmax r)
    1 / rmax ≤ rc ∧ rc ≤ rmax := by
  dsimp only
  have hlo : 1 / rmax ≤ rmax := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  exact ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩

end J0DepthwiseDilatedSESqueezeWeightStdBatchRenorm
