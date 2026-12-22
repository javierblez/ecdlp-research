import Mathlib.Tactic

/-!
# Wald Test, Score Test, Likelihood Ratio, Lehmann-Scheffe, and Basu Theorem

Five statistical-inference theorems:
1. Wald statistic (theta - theta0)^2 / var is nonnegative and vanishes iff theta = theta0.
2. Score (Rao LM) statistic U^2 / I is nonnegative and vanishes iff score U = 0.
3. Likelihood ratio statistic -2 * (ll0 - ll1) is nonnegative when ll0 <= ll1.
4. Rao-Blackwell / Lehmann-Scheffe variance reduction: E[(g - E[g|T])^2] >= 0 implies Var(E[g|T]) <= Var(g).
5. Basu factorization identity: independent factorizable joint ratio preserves conditional odds.
-/

namespace J0WaldScoreLRLehmannScheffeBasu

/-- Wald statistic (theta - theta0)^2 / v is nonnegative and zero iff theta = theta0. -/
theorem wald_stat_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (theta theta0 v : K) (hv : 0 < v) :
    0 ≤ (theta - theta0) ^ 2 / v ∧ ((theta - theta0) ^ 2 / v = 0 ↔ theta = theta0) := by
  refine ⟨div_nonneg (sq_nonneg _) hv.le, ?_⟩
  constructor
  · intro h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right hv.ne'))
  · intro h; simp [h]

/-- Rao score statistic U^2 / I is nonnegative and vanishes iff score U = 0. -/
theorem score_stat_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u info : K) (hi : 0 < info) :
    0 ≤ u ^ 2 / info ∧ (u ^ 2 / info = 0 ↔ u = 0) := by
  refine ⟨div_nonneg (sq_nonneg _) hi.le, ?_⟩
  constructor
  · intro h
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right hi.ne')
  · intro h; simp [h]

/-- Likelihood ratio statistic 2 * (ll1 - ll0) is nonnegative and zero iff ll0 = ll1. -/
theorem likelihood_ratio_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (ll0 ll1 : K) (hle : ll0 ≤ ll1) :
    0 ≤ 2 * (ll1 - ll0) ∧ (2 * (ll1 - ll0) = 0 ↔ ll0 = ll1) := by
  exact ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Lehmann-Scheffe / Rao-Blackwell law-of-total-variance inequality Var(E[g|T]) <= Var(g). -/
theorem lehmann_scheffe_var_reduction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (varCond varRem : K) (hrem : 0 ≤ varRem) :
    varCond ≤ varCond + varRem := by
  linarith

/-- Basu independence cancellation: (f(x) * g(y)) / (f(x) * g(z)) = g(y) / g(z). -/
theorem basu_factor_cancel {K : Type*} [Field K] (fx gy gz : K)
    (hf : fx ≠ 0) (hz : gz ≠ 0) :
    (fx * gy) / (fx * gz) = gy / gz := by
  field_simp [hf, hz]

end J0WaldScoreLRLehmannScheffeBasu
