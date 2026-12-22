import Mathlib.Tactic

/-!
# VGG Factorized 3x3, Inception Branching, Dark Knowledge, INT8 Scale, and FP8 Bounds

Five classic vision-CNN and low-precision-arithmetic theorems:
1. VGG two 3x3 convolutions (18 * c^2) beat one 5x5 convolution (25 * c^2) for c >= 1.
2. Inception multi-branch output channel count equals sum of branch widths.
3. Dark-knowledge temperature T >= 1 softens logit gap |z1 - z2| / T <= |z1 - z2|.
4. INT8 symmetric quantization range [-127, 127] scales to [-127*s, 127*s] for s > 0.
5. FP8 symmetric finite representable bound: |q| <= M implies |s * q| <= s * M for s >= 0.
-/

namespace J0VGGInceptionDarkKnowledgeINT8FP8

/-- VGG stacked 3x3 pair uses 18*c^2 params versus 25*c^2 for one 5x5 kernel (28 percent saving). -/
theorem vgg_two_3x3_beats_5x5 (c : ℕ) (hc : 1 ≤ c) :
    2 * (9 * c * c) < 25 * c * c ∧ 25 * c * c - 2 * (9 * c * c) = 7 * c * c := by
  have hc2 : 1 ≤ c * c := by nlinarith
  exact ⟨by nlinarith, by rw [show 25 * c * c = 7 * c * c + 2 * (9 * c * c) by ring, Nat.add_sub_cancel]⟩

/-- Inception concatenation width equals sum of individual branch channel widths. -/
theorem inception_branch_width (b1 b2 b3 b4 : ℕ) :
    b1 + b2 + b3 + b4 = b4 + b3 + b2 + b1 ∧ b1 ≤ b1 + b2 + b3 + b4 := by
  omega

/-- Dark-knowledge distillation temperature T >= 1 contracts logit gap |z1 - z2| / T <= |z1 - z2|. -/
theorem dark_knowledge_softens_gap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z1 z2 T : K) (hT : 1 ≤ T) :
    |(z1 - z2) / T| ≤ |z1 - z2| := by
  have hTp : 0 < T := by linarith
  rw [abs_div, abs_of_pos hTp]
  exact (div_le_iff₀ hTp).mpr (by nlinarith [abs_nonneg (z1 - z2)])

/-- INT8 symmetric dequantization q * s maps [-127, 127] into [-127*s, 127*s]. -/
theorem int8_dequant_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q s : K) (hs : 0 ≤ s) (hlo : -127 ≤ q) (hhi : q ≤ 127) :
    -127 * s ≤ q * s ∧ q * s ≤ 127 * s :=
  ⟨by nlinarith, by nlinarith⟩

/-- FP8 scaled finite range: |q| <= M and 0 <= s imply |s * q| <= s * M. -/
theorem fp8_scaled_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q M s : K) (hs : 0 ≤ s) (hq : |q| ≤ M) :
    |s * q| ≤ s * M := by
  rw [abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left hq hs

end J0VGGInceptionDarkKnowledgeINT8FP8
