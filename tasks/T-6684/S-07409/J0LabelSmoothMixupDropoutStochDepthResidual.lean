import Mathlib.Tactic

/-!
# Label Smoothing, Mixup, Inverted Dropout, Stochastic Depth, and Residual Connections

Five regularization and deep-architecture theorems:
1. Label smoothing (1 - e) * y + e / K preserves total probability mass 1 across K classes.
2. Mixup convex interpolation lam * x1 + (1 - lam) * x2 stays inside [min, max].
3. Inverted dropout scaling x / (1 - p) preserves exact expectation (1 - p) * (x / (1 - p)) = x.
4. Stochastic depth survival product prod p_i shrinks monotonically for p_i in [0, 1].
5. Residual skip identity y = x + F(x) yields exact difference y - x = F(x) and F = 0 => y = x.
-/

namespace J0LabelSmoothMixupDropoutStochDepthResidual

/-- Label smoothing over K >= 1 classes keeps total target distribution mass equal to 1. -/
theorem label_smoothing_mass_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 1 ≤ n) (eps : K) :
    ((1 - eps) + eps / (n : K)) + ∑ _i ∈ Finset.range (n - 1), (eps / (n : K)) = 1 := by
  have hnne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
    rw [Nat.cast_sub hn]; simp
  simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsub]
  field_simp [hnne]
  ring

/-- Mixup interpolation lam * x1 + (1 - lam) * x2 lies in [min x1 x2, max x1 x2]. -/
theorem mixup_convex_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam x1 x2 : K) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min x1 x2 ≤ lam * x1 + (1 - lam) * x2 ∧ lam * x1 + (1 - lam) * x2 ≤ max x1 x2 :=
  ⟨by nlinarith [min_le_left x1 x2, min_le_right x1 x2],
    by nlinarith [le_max_left x1 x2, le_max_right x1 x2]⟩

/-- Inverted dropout scaling x / (1 - p) keeps unbiased expectation equal to x. -/
theorem inverted_dropout_unbiased {K : Type*} [Field K] (x p : K) (hkeep : 1 - p ≠ 0) :
    (1 - p) * (x / (1 - p)) + p * 0 = x := by
  simp [mul_div_cancel₀ x hkeep]

/-- Stochastic depth survival factor p1 * p2 never exceeds either layer survival probability. -/
theorem stochastic_depth_decay {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 : K) (h10 : 0 ≤ p1) (h11 : p1 ≤ 1) (h20 : 0 ≤ p2) (h21 : p2 ≤ 1) :
    0 ≤ p1 * p2 ∧ p1 * p2 ≤ p1 ∧ p1 * p2 ≤ p2 :=
  ⟨mul_nonneg h10 h20, by nlinarith, by nlinarith⟩

/-- Residual skip connection y = x + F(x) preserves identity when F = 0 and linearizes diff. -/
theorem residual_skip_identity {K : Type*} [CommRing K] (x fx : K) :
    (x + fx) - x = fx ∧ (fx = 0 → x + fx = x) :=
  ⟨by ring, fun h => by simp [h]⟩

end J0LabelSmoothMixupDropoutStochDepthResidual
