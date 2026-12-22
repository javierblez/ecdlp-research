import Mathlib.Tactic

/-!
# Weibull Reliability, Garman-Kohlhagen, CIR Model, Hull-White, and Ulcer Index

Five reliability, quantitative-finance, and risk-metric theorems:
1. Weibull shape-scale hazard term (k / lam) * r grows strictly with shape k for lam, r > 0.
2. Garman-Kohlhagen FX forward carry factor (rd - rf) * T vanishes iff rd = rf (for T != 0).
3. CIR Feller stability condition 2 * kappa * theta > sigma^2 iff sigma^2 < 2 * kappa * theta.
4. Hull-White mean-reversion drift a * (b - r) pulls r upward when r < b.
5. Ulcer index squared drawdown average (sum d_i^2) / n is nonnegative and zero iff all d_i = 0.
-/

namespace J0WeibullGarmanCirHullWhiteUlcer

/-- Weibull hazard prefactor (k / lam) * r grows strictly with shape parameter k. -/
theorem weibull_hazard_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k1 k2 lam r : K) (hlt : k1 < k2) (hlam : 0 < lam) (hr : 0 < r) :
    (k1 / lam) * r < (k2 / lam) * r :=
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hlam) hr

/-- Garman-Kohlhagen FX carry (rd - rf) * T vanishes iff rates match rd = rf when T != 0. -/
theorem garman_kohlhagen_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    (rd rf T : K) (hT : T ≠ 0) :
    (rd - rf) * T = 0 ↔ rd = rf := by
  rw [mul_eq_zero, or_iff_left hT, sub_eq_zero]

/-- CIR Feller condition for strictly positive variance process. -/
theorem cir_feller_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (kap th sig : K) :
    0 < 2 * kap * th - sig ^ 2 ↔ sig ^ 2 < 2 * kap * th :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- Hull-White short-rate drift a * (b - r) is strictly positive iff r < b (for a > 0). -/
theorem hull_white_drift_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b r : K) (ha : 0 < a) :
    0 < a * (b - r) ↔ r < b :=
  ⟨fun h => by nlinarith, fun h => mul_pos ha (by linarith)⟩

/-- Ulcer index squared drawdown mean is nonnegative and zero iff every drawdown is zero. -/
theorem ulcer_sq_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (d : ι → K) (hs : s.Nonempty) :
    0 ≤ (∑ i ∈ s, d i ^ 2) / (s.card : K) ∧
      ((∑ i ∈ s, d i ^ 2) / (s.card : K) = 0 ↔ ∀ i ∈ s, d i = 0) := by
  have hc : (0 : K) < (s.card : K) := by exact_mod_cast hs.card_pos
  have hnn : ∀ i ∈ s, 0 ≤ d i ^ 2 := fun _ _ => sq_nonneg _
  refine ⟨div_nonneg (Finset.sum_nonneg hnn) hc.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hc.ne', Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => sq_eq_zero_iff.mp (h i hi), fun h i hi => by simp [h i hi]⟩

end J0WeibullGarmanCirHullWhiteUlcer
