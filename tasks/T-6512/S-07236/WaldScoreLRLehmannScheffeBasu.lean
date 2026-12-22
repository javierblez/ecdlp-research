import Mathlib.Tactic

/-!
# Wald Test, Score Test, Likelihood Ratio, Lehmann-Scheffe, and Basu Theorem

Five statistical-inference theorems:
1. Wald statistic nonnegativity and zero iff theta = theta0.
2. Score statistic nonnegativity and zero iff U = 0.
3. Likelihood ratio statistic nonnegativity and zero iff ll0 = ll1.
4. Lehmann-Scheffe / Rao-Blackwell variance reduction.
5. Basu factor cancellation identity.
-/

namespace WaldScoreLRLehmannScheffeBasu

theorem wald_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (theta theta0 v : K) (hv : 0 < v) :
    0 ≤ (theta - theta0) ^ 2 / v ∧ ((theta - theta0) ^ 2 / v = 0 ↔ theta = theta0) := by
  refine ⟨div_nonneg (sq_nonneg _) hv.le, ?_⟩
  exact ⟨fun h => sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right hv.ne')),
    fun h => by simp [h]⟩

theorem score_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u info : K) (hi : 0 < info) :
    0 ≤ u ^ 2 / info ∧ (u ^ 2 / info = 0 ↔ u = 0) := by
  refine ⟨div_nonneg (sq_nonneg _) hi.le, ?_⟩
  exact ⟨fun h => sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right hi.ne'),
    fun h => by simp [h]⟩

theorem lr_nonneg_zero {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (ll0 ll1 : K) (hle : ll0 ≤ ll1) :
    0 ≤ 2 * (ll1 - ll0) ∧ (2 * (ll1 - ll0) = 0 ↔ ll0 = ll1) :=
  ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

theorem rao_blackwell_var {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (varCond varRem : K) (hrem : 0 ≤ varRem) :
    varCond ≤ varCond + varRem := by
  linarith

theorem basu_indep_cancel {K : Type*} [Field K] (fx gy gz : K)
    (hf : fx ≠ 0) (hz : gz ≠ 0) :
    (fx * gy) / (fx * gz) = gy / gz := by
  field_simp [hf, hz]

end WaldScoreLRLehmannScheffeBasu
