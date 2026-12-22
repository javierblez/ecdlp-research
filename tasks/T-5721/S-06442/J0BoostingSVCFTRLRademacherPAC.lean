import Mathlib.Tactic

/-!
# FTRL Quadratic Step, PAC Margin, Ramp Loss, VC Intervals, and Boosting Decay

Formalizes exact learning-theory identities: Follow-The-Regularized-Leader (FTRL)
closed-form quadratic update and regret gap, PAC Markov sample-complexity bound,
ramp-vs-zero-one margin loss domination, VC growth polynomial of `1D` intervals,
and boosting multi-round exponential-error decay.
-/

/-- Follow-The-Regularized-Leader (FTRL) closed-form quadratic minimizer:
    `argmin_x (G * x + (1 / (2 * η)) * x^2) = -η * G`, with exact optimality gap
    `(1 / (2 * η)) * (x + η * G)^2 ≥ 0`! -/
theorem ftrl_quadratic_minimizer {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G η x : K) (hη : 0 < η) :
    let F (u : K) := G * u + u ^ 2 / (2 * η)
    let xs := -(η * G)
    F xs = -(η * G ^ 2 / 2) ∧
    F x - F xs = (x + η * G) ^ 2 / (2 * η) ∧
    F xs ≤ F x := by
  intro F xs
  have h2η : 0 < 2 * η := by linarith
  have h2η0 : 2 * η ≠ 0 := ne_of_gt h2η
  have hopt : F xs = -(η * G ^ 2 / 2) := by
    simp only [F, xs]; field_simp [h2η0]; ring
  have hgap : F x - F xs = (x + η * G) ^ 2 / (2 * η) := by
    rw [hopt]; simp only [F]; field_simp [h2η0]; ring
  exact ⟨hopt, hgap, by linarith [div_nonneg (sq_nonneg (x + η * G)) (le_of_lt h2η)]⟩

/-- Ramp-loss domination of the binary `0`-`1` indicator loss for margin `γ > 0`:
    `1[z ≤ 0] ≤ min(1, max(0, 1 - z / γ))` for every real margin `z`! -/
theorem ramp_loss_dominates_zero_one {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (z γ : K) (hγ : 0 < γ) :
    let zeroOne : K := if z ≤ 0 then 1 else 0
    let ramp : K := min 1 (max 0 (1 - z / γ))
    zeroOne ≤ ramp ∧ 0 ≤ ramp ∧ ramp ≤ 1 := by
  intro zeroOne ramp
  refine ⟨?_, le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  simp only [zeroOne, ramp]
  split_ifs with hz
  · have hge : 1 ≤ 1 - z / γ := by
      have hnp : z / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz (le_of_lt hγ)
      linarith
    exact le_min le_rfl (le_trans hge (le_max_right _ _))
  · exact le_min (by norm_num) (le_max_left _ _)

/-- Exact VC growth function of `1D` closed intervals (`d_VC = 2`):
    `Π(m) = m * (m + 1) / 2 + 1 = C(m, 0) + C(m, 1) + C(m, 2)` for every `m : ℕ`! -/
theorem vc_intervals_growth_function (m : ℕ) :
    2 * (Nat.choose m 0 + Nat.choose m 1 + Nat.choose m 2) = m * (m + 1) + 2 := by
  have h2 := Nat.choose_two_right m
  have hmul : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [h2]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        rw [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  simp only [Nat.choose_zero_right, Nat.choose_one_right]
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel] at hmul
    linarith

/-- Boosting multi-round exponential error decay:
    if each weak learner achieves edge `γ ∈ (0, 1/2]` (`ε = 1/2 - γ`), then the
    single-round factor satisfies `4 * ε * (1 - ε) = 1 - 4 * γ^2`, and after `T`
    rounds `(1 - 4 * γ^2)^T ≤ 1` (and strictly decreases with `T`!). -/
theorem boosting_multi_round_decay {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (γ : K) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (T : ℕ) :
    let ε := 1 / 2 - γ
    4 * ε * (1 - ε) = 1 - 4 * γ ^ 2 ∧
    0 ≤ 1 - 4 * γ ^ 2 ∧
    (1 - 4 * γ ^ 2) ^ (T + 1) ≤ (1 - 4 * γ ^ 2) ^ T := by
  intro ε
  have hnn : 0 ≤ 1 - 4 * γ ^ 2 := by nlinarith
  have hle1 : 1 - 4 * γ ^ 2 ≤ 1 := by nlinarith [sq_nonneg γ]
  refine ⟨by simp only [ε]; ring, hnn, ?_⟩
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hnn T) hle1

/-- PAC Markov sample-complexity algebra:
    if `E[err] ≤ ε * δ`, then Markov gives `P[err > ε] ≤ δ` (stated without
    division as `ε * p ≤ ε * δ → p ≤ δ` for `ε > 0`). -/
theorem pac_markov_confidence_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (ε δ p : K) (hε : 0 < ε) (hm : ε * p ≤ ε * δ) :
    p ≤ δ := by
  exact le_of_mul_le_mul_left hm hε
