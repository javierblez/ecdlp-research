import Mathlib.Tactic

/-!
# DropConnect, CutMix, SWA Weight Average, Polyak Average, and Global Avg Pool

Five regularization, averaging, and pooling theorems:
1. DropConnect unbiased mask scaling (1 - p) * (w / (1 - p)) = w.
2. CutMix area fraction lam = 1 - ((x2 - x1)*(y2 - y1)) / (H * W) lies in [0, 1].
3. SWA running average update (n * w + theta) / (n + 1) reproduces exact mean recurrence.
4. Polyak-Ruppert average of points in [lo, hi] stays in [lo, hi].
5. Global average pooling commutes with scalar multiplication and addition (linearity).
-/

namespace J0DropConnectCutMixSWAPolyakGAP

/-- DropConnect inverted scaling preserves expected weight value exactly. -/
theorem dropconnect_unbiased {K : Type*} [Field K] (w p : K) (hkeep : 1 - p ≠ 0) :
    (1 - p) * (w / (1 - p)) + p * 0 = w := by
  simp [mul_div_cancel₀ w hkeep]

/-- CutMix image retention ratio 1 - box / area stays in [0, 1] when 0 <= box <= area. -/
theorem cutmix_lambda_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (box area : K) (hb0 : 0 ≤ box) (hba : box ≤ area) (ha : 0 < area) :
    0 ≤ 1 - box / area ∧ 1 - box / area ≤ 1 := by
  exact ⟨by linarith [(div_le_one ha).mpr hba], by linarith [div_nonneg hb0 ha.le]⟩

/-- SWA running mean recurrence: updating mean of n weights by theta gives mean of n + 1 weights. -/
theorem swa_running_mean_step {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (S theta : K) :
    ((n : K) * (S / (n : K)) + theta) / ((n : K) + 1) = (S + theta) / ((n : K) + 1) ∨ n = 0 := by
  by_cases hn : n = 0
  · exact Or.inr hn
  · left
    have hne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    congr 1
    rw [mul_div_cancel₀ S hne]

/-- Polyak-Ruppert average (sum x_i) / |s| lies in [lo, hi] whenever every x_i in [lo, hi]. -/
theorem polyak_avg_bounds {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (x : ι → K) (lo hi : K) (hne : s.Nonempty)
    (hlo : ∀ i ∈ s, lo ≤ x i) (hhi : ∀ i ∈ s, x i ≤ hi) :
    lo ≤ (∑ i ∈ s, x i) / (s.card : K) ∧ (∑ i ∈ s, x i) / (s.card : K) ≤ hi := by
  have hcp : (0 : K) < (s.card : K) := Nat.cast_pos.mpr hne.card_pos
  refine ⟨(le_div_iff₀ hcp).mpr ?_, (div_le_iff₀ hcp).mpr ?_⟩
  · calc lo * (s.card : K) = ∑ _i ∈ s, lo := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, x i := Finset.sum_le_sum hlo
  · calc ∑ i ∈ s, x i ≤ ∑ _i ∈ s, hi := Finset.sum_le_sum hhi
      _ = hi * (s.card : K) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Global average pooling is linear in input feature maps. -/
theorem global_avg_pool_linear {ι K : Type*} [Field K]
    (s : Finset ι) (a : K) (x y : ι → K) :
    (∑ i ∈ s, (x i + a * y i)) / (s.card : K) =
      (∑ i ∈ s, x i) / (s.card : K) + a * ((∑ i ∈ s, y i) / (s.card : K)) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]

end J0DropConnectCutMixSWAPolyakGAP
