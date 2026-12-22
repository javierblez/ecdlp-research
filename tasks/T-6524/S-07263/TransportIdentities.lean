import Mathlib.Tactic

/-!
Quadratic proximal optimality, the Douglas-Rachford reflection,
Wasserstein-1 on Dirac masses, the 2-by-2 Monge inequality,
and Laplacian nonnegativity.
-/

/-- Scalar quadratic objective whose proximal point is `v / (1 + lam)`. -/
noncomputable def quadProxObjective (lam v x : ℝ) : ℝ :=
  (x - v) ^ 2 + lam * x ^ 2

/-- For `lam ≥ 0`, the proximal point of the quadratic `x ↦ x^2 / 2` is optimal. -/
theorem quadratic_proximal_optimality (lam v x : ℝ) (hlam : 0 ≤ lam) :
    quadProxObjective lam v (v / (1 + lam)) ≤ quadProxObjective lam v x := by
  have hden : 0 < 1 + lam := by linarith
  have hne : (1 + lam) ≠ 0 := ne_of_gt hden
  set p := v / (1 + lam)
  have hp : (1 + lam) * p = v := by
    unfold p
    field_simp [hne]
  have hdiff :
      quadProxObjective lam v x - quadProxObjective lam v p =
        (1 + lam) * (x - p) ^ 2 := by
    unfold quadProxObjective
    have hx : x - v = (x - p) - lam * p := by
      linarith [hp]
    have hv : p - v = -lam * p := by
      linarith [hp]
    rw [hx, hv]
    ring
  have hnonneg : 0 ≤ (1 + lam) * (x - p) ^ 2 :=
    mul_nonneg (le_of_lt hden) (sq_nonneg _)
  linarith

/-- Douglas-Rachford reflection of the quadratic proximal map. -/
theorem douglas_rachford_reflection (lam v : ℝ) (hlam : 0 ≤ lam) :
    2 * (v / (1 + lam)) - v = v * (1 - lam) / (1 + lam) := by
  have hden : (1 + lam) ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Wasserstein-1 distance of two Dirac masses on `ℝ` is the absolute difference. -/
theorem wasserstein1_dirac_metric (a b c : ℝ) :
    0 ≤ |a - b| ∧
      (|a - b| = 0 ↔ a = b) ∧
      |a - b| = |b - a| ∧
      |a - c| ≤ |a - b| + |b - c| := by
  refine ⟨abs_nonneg _, ?_, abs_sub_comm a b, abs_sub_le a b c⟩
  constructor
  · intro h
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · intro h
    simp [h]

/-- Monge inequality for two sorted pairs under absolute cost. -/
theorem monge_coupling_2x2 (x1 x2 y1 y2 : ℝ)
    (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    |x1 - y1| + |x2 - y2| ≤ |x1 - y2| + |x2 - y1| := by
  have habs_nonpos (u v : ℝ) (h : u ≤ v) : |u - v| = v - u := by
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have habs_nonneg (u v : ℝ) (h : v ≤ u) : |u - v| = u - v :=
    abs_of_nonneg (sub_nonneg.mpr h)
  by_cases h11 : x1 ≤ y1
  · by_cases h22 : x2 ≤ y2
    · rw [habs_nonpos x1 y1 h11, habs_nonpos x2 y2 h22, habs_nonpos x1 y2 (le_trans h11 hy)]
      have hgap : y1 - x2 ≤ |x2 - y1| := by
        have := le_abs_self (y1 - x2)
        rwa [abs_sub_comm] at this
      linarith
    · have hy2x2 : y2 ≤ x2 := le_of_not_ge h22
      rw [habs_nonpos x1 y1 h11, habs_nonneg x2 y2 hy2x2,
        habs_nonpos x1 y2 (le_trans h11 hy), habs_nonneg x2 y1 (le_trans hy hy2x2)]
      linarith
  · have hy1x1 : y1 ≤ x1 := le_of_not_ge h11
    by_cases h22 : x2 ≤ y2
    · rw [habs_nonneg x1 y1 hy1x1, habs_nonpos x2 y2 h22,
        habs_nonpos x1 y2 (le_trans hx h22), habs_nonneg x2 y1 (le_trans hy1x1 hx)]
      linarith
    · have hy2x2 : y2 ≤ x2 := le_of_not_ge h22
      rw [habs_nonneg x1 y1 hy1x1, habs_nonneg x2 y2 hy2x2,
        habs_nonneg x2 y1 (le_trans hy1x1 hx)]
      have hgap : x1 - y2 ≤ |x1 - y2| := le_abs_self _
      linarith

/-- A finite Laplacian quadratic form with nonnegative weights is nonnegative. -/
theorem fiedler_laplacian_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (x : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  refine Finset.sum_nonneg ?_
  intro i _
  refine Finset.sum_nonneg ?_
  intro j _
  exact mul_nonneg (hw i j) (sq_nonneg _)
