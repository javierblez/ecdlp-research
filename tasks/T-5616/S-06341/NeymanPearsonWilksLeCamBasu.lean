import Mathlib.Tactic

/-!
# Neyman-Pearson, Wilks Deviance, Le Cam Two-Point, Wald SPRT, and Kaplan-Meier

Formalizes exact theorems in hypothesis testing, minimax statistics, sequential
analysis, and survival analysis: Neyman-Pearson likelihood-ratio optimality on
finite spaces, Wilks ANOVA deviance decomposition, Le Cam's two-point lower bound,
Wald's SPRT boundary identity, and Kaplan-Meier telescoping without censoring.
-/

/-- Finite Neyman-Pearson lemma:
    if a decision rule `δstar : α → ℚ` selects `1` wherever `p i > t * q i` and `0`
    wherever `p i < t * q i` (`t ≥ 0`), then for EVERY randomized test `δ : α → ℚ`
    with `0 ≤ δ i ≤ 1` and level `∑ δ i * q i ≤ ∑ δstar i * q i`, its power
    satisfies `∑ δ i * p i ≤ ∑ δstar i * p i`! -/
theorem neyman_pearson_finite_optimality {α : Type*} [Fintype α]
    (p q δstar δ : α → ℚ) (t : ℚ) (ht : 0 ≤ t)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1)
    (hopt : ∀ i, (t * q i < p i → δstar i = 1) ∧ (p i < t * q i → δstar i = 0))
    (hlevel : (∑ i : α, δ i * q i) ≤ ∑ i : α, δstar i * q i) :
    (∑ i : α, δ i * p i) ≤ ∑ i : α, δstar i * p i := by
  have hpoint : ∀ i : α, 0 ≤ (δstar i - δ i) * (p i - t * q i) := by
    intro i
    rcases lt_trichotomy (p i) (t * q i) with hlt | heq | hgt
    · rw [(hopt i).2 hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hδ0 i]) (by linarith)
    · rw [heq, sub_self, mul_zero]
    · rw [(hopt i).1 hgt]
      exact mul_nonneg (by linarith [hδ1 i]) (by linarith)
  have hsum : 0 ≤ ∑ i : α, (δstar i - δ i) * (p i - t * q i) :=
    Finset.sum_nonneg (fun i _ => hpoint i)
  have hexp : ∑ i : α, (δstar i - δ i) * (p i - t * q i) =
      (∑ i : α, δstar i * p i - ∑ i : α, δ i * p i) -
      t * (∑ i : α, δstar i * q i - ∑ i : α, δ i * q i) := by
    have ht1 : ∀ i : α, (δstar i - δ i) * (p i - t * q i) =
        (δstar i * p i - δ i * p i) - t * (δstar i * q i - δ i * q i) := by
      intro i; ring
    simp_rw [ht1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hexp] at hsum
  nlinarith

/-- Wilks Gaussian likelihood-ratio deviance decomposition:
    on any nonempty finite sample `x : α → ℚ` with sample mean `xbar = (∑ x_i) / |α|`
    and null hypothesis `μ0`, total deviance splits orthogonally into residual
    deviance plus the Wilks LRT statistic `|α| * (xbar - μ0)^2`. -/
theorem wilks_deviance_decomposition {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℚ) (μ0 : ℚ) :
    let n : ℚ := Fintype.card α
    let xbar := (∑ i : α, x i) / n
    (∑ i : α, (x i - μ0) ^ 2) =
      (∑ i : α, (x i - xbar) ^ 2) + n * (xbar - μ0) ^ 2 := by
  intro n xbar
  have hn_pos : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos (α := α)
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hzero : ∑ i : α, (x i - xbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [xbar, n]
    field_simp [hn_ne]
    ring
  have hexp : ∀ i : α,
      (x i - μ0) ^ 2 = (x i - xbar) ^ 2 + 2 * (xbar - μ0) * (x i - xbar) + (xbar - μ0) ^ 2 := by
    intro i; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hzero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [n]
  ring

/-- Le Cam two-point minimax lower bound:
    if two error probabilities `e1, e2` satisfy `e1 + e2 ≥ 1 - tv`, then
    the worst-case risk satisfies `max e1 e2 ≥ (1 - tv) / 2`. -/
theorem le_cam_two_point_lower_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e1 e2 tv : K) (hsum : 1 - tv ≤ e1 + e2) :
    (1 - tv) / 2 ≤ max e1 e2 := by
  have h1 : e1 ≤ max e1 e2 := le_max_left _ _
  have h2 : e2 ≤ max e1 e2 := le_max_right _ _
  linarith

/-- Wald Sequential Probability Ratio Test (SPRT) exact boundary identity:
    with Type-I/II errors `α, β ∈ (0, 1/2)`, Wald boundaries `A = (1 - β) / α` and
    `B = β / (1 - α)` satisfy `0 < B < 1 < A` and `A * α + B * (1 - α) = 1`! -/
theorem wald_sprt_boundary_identity {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (α β : K)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    let A := (1 - β) / α
    let B := β / (1 - α)
    0 < B ∧ B < 1 ∧ 1 < A ∧ A * α + B * (1 - α) = 1 := by
  intro A B
  have h1α : 0 < 1 - α := by linarith
  refine ⟨div_pos hβ0 h1α, (div_lt_one h1α).mpr (by linarith),
    (one_lt_div hα0).mpr (by linarith), ?_⟩
  simp only [A, B]
  rw [div_mul_cancel₀ _ (ne_of_gt hα0), div_mul_cancel₀ _ (ne_of_gt h1α)]
  ring

/-- Kaplan-Meier product-limit survival estimator telescopes to the exact empirical
    survival function `(n - k) / n` in the uncensored case (`k ≤ n`). -/
theorem kaplan_meier_uncensored_telescoping (n k : ℕ) (hk : k ≤ n) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.range k, (1 - 1 / ((n - j : ℕ) : ℚ))) = ((n - k : ℕ) : ℚ) / (n : ℚ) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.sub_zero]
    have hnn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact (div_self hnn).symm
  | succ r ih =>
    have hr : r ≤ n := by omega
    have hpos : 1 ≤ n - r := by omega
    have hnr_ne : ((n - r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - r ≠ 0 by omega)
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Finset.prod_range_succ, ih hr]
    have hsub : ((n - (r + 1) : ℕ) : ℚ) = ((n - r : ℕ) : ℚ) - 1 := by
      have : n - r = (n - (r + 1)) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hsub]
    field_simp [hnr_ne, hn_ne]
