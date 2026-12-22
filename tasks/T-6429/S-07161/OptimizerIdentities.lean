import Mathlib.Tactic

/-!
Elementary identities for five first-order optimizers.
-/

/-- AdamW decoupled decay contracts the weight when the decay factor lies in `[0, 1]`. -/
theorem adamw_decay_contraction (w eta lam : ℝ)
    (h0 : 0 ≤ eta * lam) (h1 : eta * lam ≤ 1) :
    |(1 - eta * lam) * w| ≤ |w| := by
  have hfac : |1 - eta * lam| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(1 - eta * lam) * w| = |1 - eta * lam| * |w| := abs_mul _ _
    _ ≤ 1 * |w| := mul_le_mul_of_nonneg_right hfac (abs_nonneg w)
    _ = |w| := one_mul _

/-- An RMSProp moving average stays between the previous accumulator and the new square. -/
theorem rmsprop_ema_bounds (v g rho : ℝ)
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) :
    min v (g ^ 2) ≤ rho * v + (1 - rho) * g ^ 2 ∧
      rho * v + (1 - rho) * g ^ 2 ≤ max v (g ^ 2) := by
  have hg : 0 ≤ g ^ 2 := sq_nonneg g
  have hrho : 0 ≤ 1 - rho := by linarith
  constructor
  · by_cases h : v ≤ g ^ 2
    · have : min v (g ^ 2) = v := min_eq_left h
      rw [this]
      nlinarith
    · have h' : g ^ 2 ≤ v := le_of_not_ge h
      have : min v (g ^ 2) = g ^ 2 := min_eq_right h'
      rw [this]
      nlinarith
  · by_cases h : v ≤ g ^ 2
    · have : max v (g ^ 2) = g ^ 2 := max_eq_right h
      rw [this]
      nlinarith
    · have h' : g ^ 2 ≤ v := le_of_not_ge h
      have : max v (g ^ 2) = v := max_eq_left h'
      rw [this]
      nlinarith

/-- An AdaGrad accumulator is monotone after adding a square. -/
theorem adagrad_accumulator_monotone (G g : ℝ) : G ≤ G + g ^ 2 := by
  linarith [sq_nonneg g]

/-- The AdaDelta RMS ratio is unchanged by a nonzero common scaling. -/
theorem adadelta_scale_invariance (rmsdx rmsg c : ℝ)
    (hc : c ≠ 0) (hrms : rmsg ≠ 0) :
    (|c| * rmsdx) / (|c| * rmsg) = rmsdx / rmsg := by
  have hcabs : |c| ≠ 0 := abs_ne_zero.mpr hc
  field_simp [hcabs, hrms]

/-- A momentum step is bounded by the previous velocity and the current gradient. -/
theorem momentum_velocity_bound (v g mu : ℝ) :
    |mu * v + g| ≤ |mu| * |v| + |g| := by
  calc
    |mu * v + g| ≤ |mu * v| + |g| := abs_add_le _ _
    _ = |mu| * |v| + |g| := by rw [abs_mul]
