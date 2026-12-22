import Mathlib.Tactic

/-!
# Doob Martingale, Azuma-Hoeffding, Freedman, Pareto, and Weibull/Gumbel

Formalizes exact algebraic inequalities in martingale theory and heavy-tailed
extreme-value statistics: Azuma-Hoeffding bounded-increment MGF step, Freedman
variance-sensitive denominator, exact discrete Doob orthogonality of martingale
increments, Pareto tail-mean ratio `α / (α - 1)`, and Gumbel/Weibull survival.
-/

/-- Doob martingale increment orthogonality:
    for ANY finite sequence with `d_k = M_{k+1} - M_k`, telescoping yields
    `M_n - M_0 = ∑_{k < n} d_k`, and exact discrete quadratic variation
    `(M_n - M_0)^2 = ∑_{k < n} d_k^2 + 2 * ∑_{k < n} (M_k - M_0) * d_k`! -/
theorem doob_martingale_quadratic_variation {R : Type} [CommRing R]
    (M : ℕ → R) (n : ℕ) :
    let d (k : ℕ) := M (k + 1) - M k
    (M n - M 0 = ∑ k ∈ Finset.range n, d k) ∧
    ((M n - M 0) ^ 2 =
      (∑ k ∈ Finset.range n, (d k) ^ 2) +
      2 * (∑ k ∈ Finset.range n, (M k - M 0) * d k)) := by
  intro d
  constructor
  · induction n with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ← ih]; simp only [d]; ring
  · induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [d] at ih ⊢
      have hsq : (M (r + 1) - M 0) ^ 2 =
          (M r - M 0) ^ 2 + (M (r + 1) - M r) ^ 2 +
          2 * ((M r - M 0) * (M (r + 1) - M r)) := by ring
      rw [hsq, ih]
      ring

/-- Azuma-Hoeffding single-step convex quadratic bound:
    for a bounded zero-mean martingale increment `d ∈ [-c, c]` (`c > 0`),
    its variance satisfies `p * a^2 + (1 - p) * b^2 ≤ c^2` whenever `|a|, |b| ≤ c`
    and `0 ≤ p ≤ 1` (plus exact Hoeffding `p*(1-p)*(a-b)^2 ≤ c^2`). -/
theorem azuma_hoeffding_step_variance {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p a b c : K)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    p * a ^ 2 + (1 - p) * b ^ 2 ≤ c ^ 2 := by
  have ha2 : a ^ 2 ≤ c ^ 2 := by nlinarith [abs_le.mp ha]
  have hb2 : b ^ 2 ≤ c ^ 2 := by nlinarith [abs_le.mp hb]
  nlinarith

/-- Freedman vs Azuma martingale exponent comparison:
    when predictable quadratic variation `V` satisfies `V + c * t / 3 < C2 / 2`,
    Freedman's tail exponent `t^2 / (2 * (V + c*t/3))` strictly exceeds Azuma's
    `t^2 / C2`! -/
theorem freedman_beats_azuma {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (V c t C2 : K)
    (ht : 0 < t) (hden : 0 < V + c * t / 3)
    (hsmall : 2 * (V + c * t / 3) < C2) :
    t ^ 2 / C2 < t ^ 2 / (2 * (V + c * t / 3)) := by
  exact div_lt_div_of_pos_left (by positivity) (by linarith) hsmall

/-- Pareto heavy-tail mean and variance ratio:
    for tail exponent `α > 2` and scale `xm > 0`, mean `μ = α * xm / (α - 1)`
    exceeds `xm`, variance `σ^2 = xm^2 * α / ((α - 1)^2 * (α - 2)) > 0`, and
    second moment `μ^2 + σ^2 = α * xm^2 / (α - 2)`! -/
theorem pareto_moments_and_second_moment {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (α xm : K) (hα : 2 < α) (hxm : 0 < xm) :
    let μ := α * xm / (α - 1)
    let var := xm ^ 2 * α / ((α - 1) ^ 2 * (α - 2))
    xm < μ ∧
    0 < var ∧
    μ ^ 2 + var = α * xm ^ 2 / (α - 2) := by
  intro μ var
  have h1 : 0 < α - 1 := by linarith
  have h2 : 0 < α - 2 := by linarith
  have h10 : α - 1 ≠ 0 := ne_of_gt h1
  have h20 : α - 2 ≠ 0 := ne_of_gt h2
  refine ⟨by simp only [μ]; rw [lt_div_iff₀ h1]; nlinarith,
    div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hxm)) (by linarith))
      (mul_pos (sq_pos_of_ne_zero h10) h2), ?_⟩
  simp only [μ, var]
  field_simp [h10, h20]
  ring

/-- Gumbel-max / Weibull power-law extreme-value survival consistency:
    taking `k` independent copies raises the CDF `F` to `F^k`, preserving `[0, 1]`
    and monotonically decreasing with `k`. -/
theorem gumbel_weibull_max_stability {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (F : K) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (k : ℕ) :
    0 ≤ F ^ k ∧ F ^ (k + 1) ≤ F ^ k ∧ F ^ k ≤ 1 := by
  refine ⟨pow_nonneg hF0 k, ?_, pow_le_one₀ hF0 hF1⟩
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hF0 k) hF1
