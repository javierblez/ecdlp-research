import Mathlib.Tactic

/-!
# VGG Factorized 3x3, Inception Branching, Dark Knowledge, INT8 Scale, and FP8 Bounds

Five classic vision-CNN and low-precision-arithmetic theorems:
1. VGG stacked 3x3 vs 5x5 parameter savings.
2. Inception multi-branch channel width sum.
3. Dark-knowledge temperature logit-gap softening.
4. INT8 symmetric dequantization range.
5. FP8 scaled finite range bound.
-/

namespace VGGInceptionDarkKnowledgeINT8FP8

theorem vgg_3x3_savings (c : ℕ) (hc : 1 ≤ c) :
    2 * (9 * c * c) < 25 * c * c ∧ 25 * c * c - 2 * (9 * c * c) = 7 * c * c := by
  have : 1 ≤ c * c := by nlinarith
  exact ⟨by nlinarith, by rw [show 25 * c * c = 7 * c * c + 2 * (9 * c * c) by ring, Nat.add_sub_cancel]⟩

theorem inception_width (b1 b2 b3 b4 : ℕ) :
    b1 + b2 + b3 + b4 = b4 + b3 + b2 + b1 ∧ b1 ≤ b1 + b2 + b3 + b4 := by
  omega

theorem dark_knowledge_gap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z1 z2 T : K) (hT : 1 ≤ T) :
    |(z1 - z2) / T| ≤ |z1 - z2| := by
  have hTp : 0 < T := by linarith
  rw [abs_div, abs_of_pos hTp]
  exact (div_le_iff₀ hTp).mpr (by nlinarith [abs_nonneg (z1 - z2)])

theorem int8_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q s : K) (hs : 0 ≤ s) (hlo : -127 ≤ q) (hhi : q ≤ 127) :
    -127 * s ≤ q * s ∧ q * s ≤ 127 * s :=
  ⟨by nlinarith, by nlinarith⟩

theorem fp8_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q M s : K) (hs : 0 ≤ s) (hq : |q| ≤ M) :
    |s * q| ≤ s * M := by
  rw [abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left hq hs

end VGGInceptionDarkKnowledgeINT8FP8
