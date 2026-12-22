import Mathlib.Tactic

/-!
# LayerNorm, BatchNorm, RMSNorm, Tversky Index, and Matthews Correlation Coefficient

Five deep-learning normalization and classification-metric theorems:
1. LayerNorm affine shift invariance: centering (x + c) removes any constant offset c.
2. BatchNorm positive scale invariance: (s * x) / (s * sigma) = x / sigma for s > 0.
3. RMSNorm homogeneity: x / rms(x) is scale-invariant under positive rescaling s > 0.
4. Tversky index generalizes Dice (alpha = beta = 1/2) and Jaccard (alpha = beta = 1).
5. Matthews correlation coefficient (MCC) numerator is antisymmetric under label flip.
-/

namespace J0LayerNormBatchNormRMSNormTverskyMCC

/-- LayerNorm centering (x_i + c) - (mean + c) = x_i - mean removes additive shift c. -/
theorem layernorm_shift_invariant {K : Type*} [CommRing K] (x mu c : K) :
    (x + c) - (mu + c) = x - mu := by
  ring

/-- BatchNorm standardization (s * x - s * mu) / (s * sigma) is invariant under nonzero scale s. -/
theorem batchnorm_scale_invariant {K : Type*} [Field K]
    (x mu sigma s : K) (hsig : sigma ≠ 0) (hs : s ≠ 0) :
    (s * x - s * mu) / (s * sigma) = (x - mu) / sigma := by
  field_simp [hsig, hs]

/-- RMSNorm scaling by s > 0 leaves normalized activation x / rms invariant when rms scales by s. -/
theorem rmsnorm_scale_invariant {K : Type*} [Field K]
    (x rms s gamma : K) (hrms : rms ≠ 0) (hs : s ≠ 0) :
    gamma * ((s * x) / (s * rms)) = gamma * (x / rms) := by
  field_simp [hrms, hs]

/-- Tversky index tp / (tp + a*fp + b*fn) recovers Dice at a=b=1/2 and Jaccard at a=b=1. -/
theorem tversky_dice_jaccard {K : Type*} [Field K] [CharZero K]
    (tp fp fn : K) :
    let tv (a b : K) := tp / (tp + a * fp + b * fn)
    tv (1 / 2) (1 / 2) = (2 * tp) / (2 * tp + fp + fn) ∧
      tv 1 1 = tp / (tp + fp + fn) := by
  dsimp only
  refine ⟨?_, by ring⟩
  by_cases h : 2 * tp + fp + fn = 0
  · have h2 : tp + 1 / 2 * fp + 1 / 2 * fn = 0 := by linear_combination (1 / 2 : K) * h
    rw [h, h2, div_zero, div_zero]
  · have h2 : tp + 1 / 2 * fp + 1 / 2 * fn ≠ 0 := by
      intro hz; exact h (by linear_combination (2 : K) * hz)
    field_simp [h, h2]

/-- MCC numerator (tp*tn - fp*fn) flips sign when predictions swap (tp<->fp, tn<->fn) and squares equal. -/
theorem mcc_symmetry_and_perfect {K : Type*} [CommRing K]
    (tp tn fp fn : K) :
    let num (a b c d : K) := a * b - c * d
    num fp fn tp tn = -(num tp tn fp fn) ∧
      num tp tn fp fn = num tn tp fn fp ∧
      (num tp tn fp fn) ^ 2 = (num fp fn tp tn) ^ 2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end J0LayerNormBatchNormRMSNormTverskyMCC
