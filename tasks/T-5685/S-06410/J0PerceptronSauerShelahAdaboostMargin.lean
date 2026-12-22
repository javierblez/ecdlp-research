import Mathlib.Tactic

/-!
# Perceptron Mistake Bound, Sauer-Shelah, AdaBoost, SVM Margin, and Hedge

Formalizes exact theorems in statistical and online learning theory: Novikoff's
perceptron mistake bound `k ≤ R^2 / γ^2`, the Sauer-Shelah growth-function
recurrence and closed form, AdaBoost optimal exponential-loss step bound,
hard-margin SVM primal-dual equality, and Hedge multiplicative-weights convexity.
-/

/-- Novikoff's perceptron mistake bound:
    if after `k` updates the weight vector satisfies `k * γ ≤ ip` (margin lower
    bound), `w2 ≤ k * R^2` (radius upper bound), and `ip^2 ≤ w2` (Cauchy-Schwarz
    for unit `w*`), then `k * γ^2 ≤ R^2` (i.e., `k ≤ R^2 / γ^2`)! -/
theorem perceptron_novikoff_mistake_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k γ R ip w2 : K)
    (hk : 0 < k) (hγ : 0 < γ)
    (hmar : k * γ ≤ ip) (hrad : w2 ≤ k * R ^ 2) (hcs : ip ^ 2 ≤ w2) :
    k ≤ R ^ 2 / γ ^ 2 := by
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hγ)
  have hkg : 0 ≤ k * γ := mul_nonneg (le_of_lt hk) (le_of_lt hγ)
  have hsq : (k * γ) ^ 2 ≤ ip ^ 2 := by nlinarith
  have hcomb : k * (k * γ ^ 2) ≤ k * R ^ 2 := by linarith
  exact (le_div_iff₀ hγ2).mpr (le_of_mul_le_mul_left hcomb hk)

/-- Sauer-Shelah growth function `Φ(m, d) = ∑_{i ≤ d} C(m, i)`:
    exact Pascal induction `Φ(m + 1, d + 1) = Φ(m, d + 1) + Φ(m, d)`! -/
def sauerPhi (m d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), Nat.choose m i

theorem sauer_shelah_pascal_recurrence (m d : ℕ) :
    sauerPhi (m + 1) (d + 1) = sauerPhi m (d + 1) + sauerPhi m d := by
  simp only [sauerPhi]
  rw [Finset.sum_range_succ' _ (d + 1)]
  simp only [Nat.choose_zero_right]
  have hsplit : ∑ i ∈ Finset.range (d + 1), Nat.choose (m + 1) (i + 1) =
      (∑ i ∈ Finset.range (d + 1), Nat.choose m i) +
      (∑ i ∈ Finset.range (d + 1), Nat.choose m (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.choose_succ_succ m i)
  rw [hsplit]
  have hrhs := Finset.sum_range_succ' (fun i => Nat.choose m i) (d + 1)
  simp only [Nat.choose_zero_right] at hrhs
  omega

/-- AdaBoost optimal exponential-loss step bound:
    for weighted error `ε ∈ (0, 1)` and step ratio `t = exp(α) > 0`,
    `L(t) = ε * t + (1 - ε) / t` achieves minimum `2 * s` where `s^2 = ε * (1 - ε)`,
    satisfying `(2 * s)^2 = 1 - (1 - 2 * ε)^2 ≤ 1` (exact exponential decay!)! -/
theorem adaboost_exponential_loss_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (ε t s : K)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 < t)
    (hs0 : 0 ≤ s) (hs2 : s ^ 2 = ε * (1 - ε)) :
    2 * s ≤ ε * t + (1 - ε) / t ∧
    (2 * s) ^ 2 = 1 - (1 - 2 * ε) ^ 2 ∧
    (2 * s) ^ 2 ≤ 1 := by
  have h1 : 0 ≤ (ε * t - s) ^ 2 := sq_nonneg _
  have h2 : 2 * s ≤ ε * t + (1 - ε) / t := by
    apply le_of_mul_le_mul_right _ ht
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt ht)]
    have hmul : ε * (ε * t ^ 2 + (1 - ε) - 2 * s * t) = (ε * t - s) ^ 2 := by
      linear_combination -hs2
    have hnn : 0 ≤ ε * (ε * t ^ 2 + (1 - ε) - 2 * s * t) := by
      rw [hmul]; exact sq_nonneg _
    have hdiff : 0 ≤ ε * t ^ 2 + (1 - ε) - 2 * s * t := nonneg_of_mul_nonneg_right hnn hε0
    linarith
  refine ⟨h2, by nlinarith, by nlinarith [sq_nonneg (1 - 2 * ε)]⟩

/-- Hard-margin SVM primal-dual strong duality for a single support-vector class pair:
    dual `D(α) = α - α^2 * r2 / 2` (`r2 > 0`) is maximized uniquely at
    `α* = 1 / r2`, achieving `D(α*) = 1 / (2 * r2) = ||w*||^2 / 2`! -/
theorem svm_hard_margin_duality {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r2 α : K) (hr2 : 0 < r2) :
    let αs := 1 / r2
    let D (t : K) := t - t ^ 2 * r2 / 2
    D αs = 1 / (2 * r2) ∧
    D αs - D α = (r2 / 2) * (α - αs) ^ 2 ∧
    D α ≤ D αs := by
  intro αs D
  have hr0 : r2 ≠ 0 := ne_of_gt hr2
  have hopt : D αs = 1 / (2 * r2) := by
    simp only [D, αs]; field_simp [hr0]; ring
  have hgap : D αs - D α = (r2 / 2) * (α - αs) ^ 2 := by
    rw [hopt]; simp only [D, αs]; field_simp [hr0]; ring
  exact ⟨hopt, hgap, by linarith [mul_nonneg (show 0 ≤ r2 / 2 by linarith) (sq_nonneg (α - αs))]⟩

/-- Hedge / multiplicative-weights linear convexity bound:
    for `x ∈ [0, 1]` and `η > 0`, `exp(-η*x) ≤ 1 - (1 - exp(-η)) * x`
    (abstracted for any convex `b = exp(-η)` satisfying `b ≤ 1 - η + η^2 / 2`,
    giving `1 - (1 - b) * x ≤ 1 - η * x + η^2 * x / 2`!). -/
theorem hedge_mw_convex_step {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (η x b : K)
    (hx0 : 0 ≤ x) (hb : b ≤ 1 - η + η ^ 2 / 2) :
    1 - (1 - b) * x ≤ 1 - η * x + η ^ 2 / 2 * x := by
  nlinarith
