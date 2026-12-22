import Mathlib.Tactic

/-!
# Weibull Reliability, Garman-Kohlhagen, CIR Model, Hull-White, and Ulcer Index

Five reliability, quantitative-finance, and risk-metric theorems:
1. Weibull hazard shape monotonicity.
2. Garman-Kohlhagen FX carry zero iff.
3. CIR Feller stability condition iff.
4. Hull-White mean-reversion drift iff.
5. Ulcer index squared drawdown mean zero iff.
-/

namespace WeibullGarmanCirHullWhiteUlcer

theorem weibull_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k1 k2 lam r : K) (hlt : k1 < k2) (hlam : 0 < lam) (hr : 0 < r) :
    (k1 / lam) * r < (k2 / lam) * r :=
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hlam) hr

theorem gk_zero_iff {K : Type*} [CommRing K] [IsDomain K] (rd rf T : K) (hT : T ≠ 0) :
    (rd - rf) * T = 0 ↔ rd = rf := by
  rw [mul_eq_zero, or_iff_left hT, sub_eq_zero]

theorem cir_feller_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (kap th sig : K) : 0 < 2 * kap * th - sig ^ 2 ↔ sig ^ 2 < 2 * kap * th :=
  ⟨fun h => by linarith, fun h => by linarith⟩

theorem hw_drift_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b r : K) (ha : 0 < a) : 0 < a * (b - r) ↔ r < b :=
  ⟨fun h => by nlinarith, fun h => mul_pos ha (by linarith)⟩

theorem ulcer_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (d : ι → K) (hs : s.Nonempty) :
    0 ≤ (∑ i ∈ s, d i ^ 2) / (s.card : K) ∧
      ((∑ i ∈ s, d i ^ 2) / (s.card : K) = 0 ↔ ∀ i ∈ s, d i = 0) := by
  have hc : (0 : K) < (s.card : K) := by exact_mod_cast hs.card_pos
  have hnn : ∀ i ∈ s, 0 ≤ d i ^ 2 := fun _ _ => sq_nonneg _
  refine ⟨div_nonneg (Finset.sum_nonneg hnn) hc.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hc.ne', Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => sq_eq_zero_iff.mp (h i hi), fun h i hi => by simp [h i hi]⟩

end WeibullGarmanCirHullWhiteUlcer
