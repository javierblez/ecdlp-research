import Mathlib.Tactic

/-!
# Cosine Schedule, Warmup, Gradient Clipping, Loss Scaling, and Knowledge Distillation

Five deep-learning training-recipe theorems:
1. Linear warmup lr * (t / T) starts at 0, reaches lr at t = T, and increases strictly.
2. Cosine-style quadratic annealing lr_min + (lr_max - lr_min) * (1 - u)^2 stays in [lr_min, lr_max].
3. Global gradient norm clipping min(1, c / ||g||) * ||g|| <= c always holds.
4. Mixed-precision loss scaling (S * g) / S recovers exact unscaled gradient for S > 0.
5. Knowledge distillation loss (1 - a) * L_CE + a * L_KD lies inside [min, max].
-/

namespace J0CosineWarmupGradClipLossScaleKD

/-- Linear learning-rate warmup stays in [0, lr], hits lr at t = T, and increases strictly. -/
theorem warmup_lr_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lr t1 t2 T : K) (hlr : 0 < lr) (hT : 0 < T) (h0 : 0 ≤ t1) (hlt : t1 < t2) (hT2 : t2 ≤ T) :
    let w (t : K) := lr * (t / T)
    w 0 = 0 ∧ w T = lr ∧ w t1 < w t2 ∧ w t2 ≤ lr := by
  dsimp only
  refine ⟨by simp, by field_simp [hT.ne'], ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hT) hlr
  · have : t2 / T ≤ 1 := (div_le_one hT).mpr hT2
    nlinarith

/-- Quadratic cosine-schedule envelope stays inside [lmin, lmax] on u in [0, 1]. -/
theorem cosine_schedule_envelope {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lmin lmax u : K) (hmin : lmin ≤ lmax) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let lr := lmin + (lmax - lmin) * (1 - u) ^ 2
    lmin ≤ lr ∧ lr ≤ lmax := by
  dsimp only
  have hq0 : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have hq1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Gradient clipping factor min(1, c / ng) caps effective norm at c and preserves small gradients. -/
theorem grad_clip_norm_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ng c : K) (hng : 0 < ng) (hc : 0 ≤ c) :
    let clipped := min 1 (c / ng) * ng
    0 ≤ clipped ∧ clipped ≤ c ∧ (ng ≤ c → clipped = ng) := by
  dsimp only
  refine ⟨mul_nonneg (le_min (by norm_num) (div_nonneg hc hng.le)) hng.le, ?_, ?_⟩
  · calc min 1 (c / ng) * ng ≤ (c / ng) * ng := mul_le_mul_of_nonneg_right (min_le_right _ _) hng.le
      _ = c := div_mul_cancel₀ c hng.ne'
  · intro hle
    have : 1 ≤ c / ng := (one_le_div hng).mpr hle
    rw [min_eq_left this, one_mul]

/-- Mixed-precision loss scaling followed by unscaling recovers exact gradient for any S != 0. -/
theorem loss_scaling_exact_invert {K : Type*} [Field K] (S g : K) (hS : S ≠ 0) :
    (S * g) / S = g := by
  field_simp [hS]

/-- Knowledge distillation convex combination stays inside [min Lce Lkd, max Lce Lkd]. -/
theorem knowledge_distill_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a lce lkd : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min lce lkd ≤ (1 - a) * lce + a * lkd ∧ (1 - a) * lce + a * lkd ≤ max lce lkd :=
  ⟨by nlinarith [min_le_left lce lkd, min_le_right lce lkd],
    by nlinarith [le_max_left lce lkd, le_max_right lce lkd]⟩

end J0CosineWarmupGradClipLossScaleKD
