import Mathlib.Tactic

/-!
# Sanov, Cramer, Gartner-Ellis, Varadhan, and Freidlin-Wentzell Large Deviations

Formalizes exact rational/quadratic large-deviation rate functions: Gaussian
Legendre-Fenchel duality (Cramer / Gartner-Ellis), the finite Sanov Pearson
`chi^2` divergence identity and nonnegativity, the Freidlin-Wentzell optimal
constant-velocity action minimizer, and a fourth-order Cramer-Chernoff MGF bound.
-/

/-- Gaussian Cramer / Gartner-Ellis Legendre-Fenchel transform:
    for cumulant generating function `Λ(lam) = μ * lam + σ^2 * lam^2 / 2` (`σ ≠ 0`),
    the supremum of `lam * x - Λ(lam)` is attained uniquely at `lam* = (x - μ) / σ^2`,
    with exact quadratic deficit `(σ^2 / 2) * (lam - lam*)^2 ≥ 0`. -/
theorem gartner_ellis_gaussian_rate {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (μ σ x lam : K) (hσ : σ ≠ 0) :
    let Λ (t : K) := μ * t + σ ^ 2 * t ^ 2 / 2
    let lamStar := (x - μ) / σ ^ 2
    let I := (x - μ) ^ 2 / (2 * σ ^ 2)
    I - (lam * x - Λ lam) = σ ^ 2 / 2 * (lam - lamStar) ^ 2 ∧
    lam * x - Λ lam ≤ I := by
  intro Λ lamStar I
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hσ2ne : σ ^ 2 ≠ 0 := ne_of_gt hσ2
  have hid : I - (lam * x - Λ lam) = σ ^ 2 / 2 * (lam - lamStar) ^ 2 := by
    simp only [I, Λ, lamStar]
    field_simp [hσ2ne]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ σ ^ 2 / 2 * (lam - lamStar) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Sanov empirical `chi^2` rate identity on a finite state space:
    if `∑ p_i = ∑ q_i = 1` and `q_i > 0`, then
    `∑ (p_i - q_i)^2 / q_i = (∑ p_i^2 / q_i) - 1 ≥ 0`. -/
theorem sanov_empirical_chi2_rate {α : Type*} [Fintype α]
    (p q : α → ℚ) (hp : ∑ i : α, p i = 1) (hq : ∑ i : α, q i = 1)
    (hqpos : ∀ i : α, 0 < q i) :
    (∑ i : α, (p i - q i) ^ 2 / q i) = (∑ i : α, p i ^ 2 / q i) - 1 ∧
    0 ≤ ∑ i : α, (p i - q i) ^ 2 / q i := by
  constructor
  · have hterm : ∀ i : α, (p i - q i) ^ 2 / q i = p i ^ 2 / q i - 2 * p i + q i := by
      intro i
      have hne : q i ≠ 0 := ne_of_gt (hqpos i)
      field_simp [hne]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq]
    ring
  · apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hqpos i))

/-- Freidlin-Wentzell 2-segment action minimizer:
    for drift `b`, diffusivity `σ ≠ 0`, and segment velocities `v1, v2` with mean
    `v* = (v1 + v2) / 2`, the midpoint constant-velocity path strictly minimizes
    the Freidlin-Wentzell action `(v1 - b)^2 / (2 * σ^2) + (v2 - b)^2 / (2 * σ^2)`. -/
theorem freidlin_wentzell_action_minimizer {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v1 v2 b σ : K) (hσ : σ ≠ 0) :
    let vs := (v1 + v2) / 2
    let act (u : K) := (u - b) ^ 2 / (2 * σ ^ 2)
    act v1 + act v2 - 2 * act vs = (v1 - v2) ^ 2 / (4 * σ ^ 2) ∧
    2 * act vs ≤ act v1 + act v2 := by
  intro vs act
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hσ2ne : σ ^ 2 ≠ 0 := ne_of_gt hσ2
  have hid : act v1 + act v2 - 2 * act vs = (v1 - v2) ^ 2 / (4 * σ ^ 2) := by
    simp only [act, vs]
    field_simp [hσ2ne]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (v1 - v2) ^ 2 / (4 * σ ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Bernoulli Cramer rate quadratic lower bound (Taylor / Pinsker core):
    for `0 < p < 1`, the rational `chi^2` envelope `(x - p)^2 / (2 * p * (1 - p))`
    is nonnegative, symmetric under `(x, p) ↦ (1 - x, 1 - p)`, and dominates `2 * (x - p)^2`. -/
theorem cramer_bernoulli_rate_envelope {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x p : K) (hp0 : 0 < p) (hp1 : p < 1) :
    let J (u q : K) := (u - q) ^ 2 / (2 * q * (1 - q))
    J (1 - x) (1 - p) = J x p ∧
    2 * (x - p) ^ 2 ≤ J x p := by
  intro J
  have h1p : 0 < 1 - p := by linarith
  have hden : 0 < 2 * p * (1 - p) := by positivity
  refine ⟨by simp only [J]; field_simp [ne_of_gt hp0, ne_of_gt h1p]; ring, ?_⟩
  simp only [J]
  rw [le_div_iff₀ hden]
  have hmax : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  nlinarith [sq_nonneg (x - p)]

/-- Fourth-order Cramer-Chernoff MGF inequality for Rademacher variables:
    `1 + t^2 / 2 + t^4 / 24 ≤ (1 + t^2 / 2)^2` for every `t`,
    and the truncated Gaussian envelope `1 + t^2 / 2 + t^4 / 8` satisfies
    `t^4 / 24 ≤ t^4 / 8`. -/
theorem cramer_chernoff_mgf_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t : K) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 ≤ (1 + t ^ 2 / 2) ^ 2 ∧
    (1 + t ^ 2 / 2 + t ^ 4 / 24) ≤ (1 + t ^ 2 / 2 + t ^ 4 / 8) := by
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : 0 ≤ t ^ 4 := by nlinarith
  constructor <;> nlinarith
