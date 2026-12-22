import Mathlib.Tactic

/-!
# LayerNorm, BatchNorm, RMSNorm, Tversky Index, and Matthews Correlation Coefficient

Five neural normalization and classification-metric theorems:
1. LayerNorm centering removes additive constant shifts.
2. BatchNorm standardization is invariant under nonzero rescaling.
3. RMSNorm normalization is invariant under positive rescaling.
4. Tversky index unifies Dice (1/2, 1/2) and Jaccard (1, 1).
5. MCC numerator flips sign under label swap and preserves its square.
-/

namespace LayerNormBatchNormRMSNormTverskyMCC

/-- LayerNorm centering removes any additive shift c. -/
theorem layernorm_shift_inv {K : Type*} [CommRing K] (x mu c : K) :
    (x + c) - (mu + c) = x - mu := by
  ring

/-- BatchNorm standardization is invariant under nonzero scale s. -/
theorem batchnorm_scale_inv {K : Type*} [Field K]
    (x mu sigma s : K) (hsig : sigma ≠ 0) (hs : s ≠ 0) :
    (s * x - s * mu) / (s * sigma) = (x - mu) / sigma := by
  field_simp [hsig, hs]

/-- RMSNorm scaled activation is invariant under nonzero rescaling s. -/
theorem rmsnorm_scale_inv {K : Type*} [Field K]
    (x rms s gamma : K) (hrms : rms ≠ 0) (hs : s ≠ 0) :
    gamma * ((s * x) / (s * rms)) = gamma * (x / rms) := by
  field_simp [hrms, hs]

/-- Tversky index recovers Dice at (1/2, 1/2) and Jaccard at (1, 1). -/
theorem tversky_unifies_dice_jaccard {K : Type*} [Field K] [CharZero K]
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

/-- MCC numerator antisymmetry under label swap and invariance of its square. -/
theorem mcc_label_swap_symmetry {K : Type*} [CommRing K]
    (tp tn fp fn : K) :
    let num (a b c d : K) := a * b - c * d
    num fp fn tp tn = -(num tp tn fp fn) ∧
      num tp tn fp fn = num tn tp fn fp ∧
      (num tp tn fp fn) ^ 2 = (num fp fn tp tn) ^ 2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end LayerNormBatchNormRMSNormTverskyMCC
