import Mathlib.Tactic

/-!
# Cosine Schedule, Warmup, Gradient Clipping, Loss Scaling, and Knowledge Distillation

Five deep-learning training-recipe theorems:
1. Linear warmup bounds and strict monotonicity.
2. Cosine-schedule quadratic envelope bounds.
3. Gradient clipping norm cap.
4. Loss scaling exact inverse.
5. Knowledge distillation convex bounds.
-/

namespace CosineWarmupGradClipLossScaleKD

theorem warmup_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lr t1 t2 T : K) (hlr : 0 < lr) (hT : 0 < T) (h0 : 0 ≤ t1) (hlt : t1 < t2) (hT2 : t2 ≤ T) :
    let w (t : K) := lr * (t / T)
    w 0 = 0 ∧ w T = lr ∧ w t1 < w t2 ∧ w t2 ≤ lr := by
  dsimp only
  exact ⟨by simp, by field_simp [hT.ne'],
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hT) hlr,
    by nlinarith [(div_le_one hT).mpr hT2]⟩

theorem cosine_envelope {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lmin lmax u : K) (hmin : lmin ≤ lmax) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    lmin ≤ lmin + (lmax - lmin) * (1 - u) ^ 2 ∧
      lmin + (lmax - lmin) * (1 - u) ^ 2 ≤ lmax := by
  have hq0 : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have hq1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

theorem grad_clip_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ng c : K) (hng : 0 < ng) (hc : 0 ≤ c) :
    let clipped := min 1 (c / ng) * ng
    0 ≤ clipped ∧ clipped ≤ c ∧ (ng ≤ c → clipped = ng) := by
  dsimp only
  refine ⟨mul_nonneg (le_min (by norm_num) (div_nonneg hc hng.le)) hng.le, ?_, ?_⟩
  · calc min 1 (c / ng) * ng ≤ (c / ng) * ng := mul_le_mul_of_nonneg_right (min_le_right _ _) hng.le
      _ = c := div_mul_cancel₀ c hng.ne'
  · intro hle; rw [min_eq_left ((one_le_div hng).mpr hle), one_mul]

theorem loss_scale_inv {K : Type*} [Field K] (S g : K) (hS : S ≠ 0) :
    (S * g) / S = g := by
  field_simp [hS]

theorem kd_convex_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a lce lkd : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min lce lkd ≤ (1 - a) * lce + a * lkd ∧ (1 - a) * lce + a * lkd ≤ max lce lkd :=
  ⟨by nlinarith [min_le_left lce lkd, min_le_right lce lkd],
    by nlinarith [le_max_left lce lkd, le_max_right lce lkd]⟩

end CosineWarmupGradClipLossScaleKD
