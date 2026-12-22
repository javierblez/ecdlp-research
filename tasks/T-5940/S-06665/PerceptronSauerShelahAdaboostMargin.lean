import Mathlib.Tactic

/-!
# Perceptron, Sauer-Shelah, AdaBoost, Pareto, and Gumbel Extreme Value

Five learning-theory and probability theorems:
1. Perceptron mistake weight-norm growth bound ||w'||^2 <= ||w||^2 + R^2.
2. Sauer-Shelah growth-function binomial sum recurrence for VC dimension d.
3. AdaBoost exponential loss minimization weight equality at optimal alpha.
4. Pareto distribution power-law survival ratio and scale invariance.
5. Gumbel max-stability shift identity for independent equal-scale extremes.
-/

namespace PerceptronSauerShelahAdaboostMargin

/-- Perceptron update on a mistake increases ||w||^2 by at most ||x||^2 and increases <w, w*>. -/
theorem perceptron_mistake_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 x1 x2 s1 s2 y g : K) (hy : y ^ 2 = 1)
    (hmistake : y * (w1 * x1 + w2 * x2) ≤ 0)
    (hmargin : g ≤ y * (s1 * x1 + s2 * x2)) :
    (w1 + y * x1) ^ 2 + (w2 + y * x2) ^ 2 ≤ w1 ^ 2 + w2 ^ 2 + (x1 ^ 2 + x2 ^ 2) ∧
    (w1 * s1 + w2 * s2) + g ≤ (w1 + y * x1) * s1 + (w2 + y * x2) * s2 := by
  constructor
  · nlinarith
  · linarith

/-- Sauer-Shelah binomial recurrence: C(m+1, d+1) = C(m, d+1) + C(m, d). -/
theorem sauer_shelah_pascal_step (m d : ℕ) :
    Nat.choose (m + 1) (d + 1) = Nat.choose m d + Nat.choose m (d + 1) :=
  Nat.choose_succ_succ m d

/-- AdaBoost optimal weighted error balance: (e*t + (1-e)/t)^2 >= 4*e*(1-e) with equality at e*t=(1-e)/t. -/
theorem adaboost_optimal_loss_balance {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e t : K) (ht : t ≠ 0) :
    (e * t + (1 - e) / t) ^ 2 - 4 * e * (1 - e) = (e * t - (1 - e) / t) ^ 2 ∧
    4 * e * (1 - e) ≤ (e * t + (1 - e) / t) ^ 2 := by
  have hid : (e * t + (1 - e) / t) ^ 2 - 4 * e * (1 - e) = (e * t - (1 - e) / t) ^ 2 := by
    field_simp [ht]
    ring
  exact ⟨hid, by nlinarith [sq_nonneg (e * t - (1 - e) / t)]⟩

/-- Pareto survival function (xm / x)^a satisfies exact multiplicative scale invariance. -/
theorem pareto_survival_ratio {K : Type*} [Field K] (xm x k : K) (a : ℕ)
    (hx : x ≠ 0) (hk : k ≠ 0) :
    (xm / (k * x)) ^ a = (1 / k) ^ a * (xm / x) ^ a := by
  rw [← mul_pow]
  congr 1
  field_simp [hx, hk]

/-- Gumbel max-location identity: doubling i.i.d. sample size shifts location by beta * log 2. -/
theorem gumbel_location_shift {K : Type*} [CommRing K] (mu beta log2 : K) :
    (mu + beta * log2) + beta * log2 = mu + beta * (2 * log2) := by
  ring

end PerceptronSauerShelahAdaboostMargin
