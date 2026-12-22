import Mathlib.Tactic

/-!
# ARIMA Differencing, Exponential Smoothing, Durbin-Watson, Hausman, and Cointegration

Five time-series and econometrics theorems:
1. ARIMA first-difference operator is linear and annihilates constant series.
2. Exponential smoothing contracts absolute forecast error by (1 - alpha).
3. Durbin-Watson approximation 2 * (1 - rho) lies in [0, 4] with endpoints 0, 2, 4.
4. Hausman test statistic (b1 - b0)^2 / dv is nonnegative and zero iff b1 = b0.
5. Cointegrating residual y - beta * x is invariant under common equilibrium shift.
-/

namespace ARIMAExpSmoothDurbinWatsonHausmanCoint

/-- ARIMA first-difference operator is linear and annihilates constant sequences. -/
theorem arima_first_diff_linear {K : Type*} [CommRing K] (x y : ℕ → K) (a b c : K) (t : ℕ) :
    let diff (f : ℕ → K) (n : ℕ) := f (n + 1) - f n
    diff (fun n => a * x n + b * y n) t = a * diff x t + b * diff y t ∧
      diff (fun _ => c) t = 0 := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Simple exponential smoothing contracts absolute error by factor (1 - alpha). -/
theorem exp_smooth_contraction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (alpha y L : K) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let L' := alpha * y + (1 - alpha) * L
    |L' - y| = (1 - alpha) * |L - y| ∧ |L' - y| ≤ |L - y| := by
  dsimp only
  have h1 : alpha * y + (1 - alpha) * L - y = (1 - alpha) * (L - y) := by ring
  rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1)]
  exact ⟨rfl, by nlinarith [abs_nonneg (L - y)]⟩

/-- Durbin-Watson approximation DW = 2 * (1 - rho) spans [0, 4]. -/
theorem durbin_watson_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho : K) (hl : -1 ≤ rho) (hu : rho ≤ 1) :
    let dw := 2 * (1 - rho)
    0 ≤ dw ∧ dw ≤ 4 ∧ (dw = 2 ↔ rho = 0) ∧ (dw = 0 ↔ rho = 1) ∧ (dw = 4 ↔ rho = -1) := by
  dsimp only
  exact ⟨by linarith, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Hausman specification statistic is nonnegative and vanishes iff b1 = b0. -/
theorem hausman_test_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b1 b0 dv : K) (hdv : 0 < dv) :
    0 ≤ (b1 - b0) ^ 2 / dv ∧ ((b1 - b0) ^ 2 / dv = 0 ↔ b1 = b0) := by
  refine ⟨div_nonneg (sq_nonneg _) hdv.le, ?_⟩
  constructor
  · intro h
    have hsq : (b1 - b0) ^ 2 = 0 := (div_eq_zero_iff.mp h).resolve_right hdv.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h; simp [h]

/-- Cointegrating residual y - beta * x equals u and stays invariant under (d, beta * d). -/
theorem cointegration_shift_invariant {K : Type*} [CommRing K]
    (x y u beta d : K) (heq : y = beta * x + u) :
    y - beta * x = u ∧ (y + beta * d) - beta * (x + d) = u := by
  exact ⟨by rw [heq]; ring, by rw [heq]; ring⟩

end ARIMAExpSmoothDurbinWatsonHausmanCoint
