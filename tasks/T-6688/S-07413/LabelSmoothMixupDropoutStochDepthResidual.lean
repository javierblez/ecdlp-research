import Mathlib.Tactic

/-!
# Label Smoothing, Mixup, Inverted Dropout, Stochastic Depth, and Residual Connections

Five regularization and deep-architecture theorems:
1. Label smoothing preserves total probability mass 1.
2. Mixup convex interpolation bounds.
3. Inverted dropout preserves unbiased expectation.
4. Stochastic depth survival decay.
5. Residual skip connection identity.
-/

namespace LabelSmoothMixupDropoutStochDepthResidual

theorem label_smooth_mass {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 1 ≤ n) (eps : K) :
    ((1 - eps) + eps / (n : K)) + ∑ _i ∈ Finset.range (n - 1), (eps / (n : K)) = 1 := by
  have hnne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub hn]; simp
  simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsub]
  field_simp [hnne]
  ring

theorem mixup_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam x1 x2 : K) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min x1 x2 ≤ lam * x1 + (1 - lam) * x2 ∧ lam * x1 + (1 - lam) * x2 ≤ max x1 x2 :=
  ⟨by nlinarith [min_le_left x1 x2, min_le_right x1 x2],
    by nlinarith [le_max_left x1 x2, le_max_right x1 x2]⟩

theorem dropout_unbiased {K : Type*} [Field K] (x p : K) (hkeep : 1 - p ≠ 0) :
    (1 - p) * (x / (1 - p)) + p * 0 = x := by
  simp [mul_div_cancel₀ x hkeep]

theorem stoch_depth_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 : K) (h10 : 0 ≤ p1) (h11 : p1 ≤ 1) (h20 : 0 ≤ p2) (h21 : p2 ≤ 1) :
    0 ≤ p1 * p2 ∧ p1 * p2 ≤ p1 ∧ p1 * p2 ≤ p2 :=
  ⟨mul_nonneg h10 h20, by nlinarith, by nlinarith⟩

theorem residual_skip_id {K : Type*} [CommRing K] (x fx : K) :
    (x + fx) - x = fx ∧ (fx = 0 → x + fx = x) :=
  ⟨by ring, fun h => by simp [h]⟩

end LabelSmoothMixupDropoutStochDepthResidual
