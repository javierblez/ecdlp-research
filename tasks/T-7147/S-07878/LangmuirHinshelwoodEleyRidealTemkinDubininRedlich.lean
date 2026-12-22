import Mathlib.Tactic

/-!
# Langmuir-Hinshelwood, Eley-Rideal, Temkin, Dubinin-Radushkevich, and Redlich-Peterson

Five heterogeneous-catalysis and adsorption-isotherm theorems:
1. Langmuir-Hinshelwood denominator lower bound.
2. Eley-Rideal rate upper bound.
3. Temkin drop zero iff equal.
4. Dubinin-Radushkevich energy zero iff zero potential.
5. Redlich-Peterson linear upper bound.
-/

namespace LangmuirHinshelwoodEleyRidealTemkinDubininRedlich

theorem lh_denom {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (KA pA KB pB : K) (hA : 0 ≤ KA * pA) (hB : 0 ≤ KB * pB) :
    1 ≤ (1 + KA * pA + KB * pB) ^ 2 := by
  nlinarith

theorem er_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k Ka pA pB : K) (hk : 0 < k) (hKa : 0 ≤ Ka) (hpA : 0 ≤ pA) (hpB : 0 < pB) :
    k * Ka * pA * pB / (1 + Ka * pA) < k * pB :=
  (div_lt_iff₀ (by nlinarith)).mpr (by nlinarith)

theorem temkin_iff {K : Type*} [CommRing K] [IsDomain K] (B a b : K) (hB : B ≠ 0) :
    B * (a - b) = 0 ↔ a = b := by
  rw [mul_eq_zero, or_iff_right hB, sub_eq_zero]

theorem dr_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta eps : K) (hb : 0 < beta) :
    0 ≤ beta * eps ^ 2 ∧ (beta * eps ^ 2 = 0 ↔ eps = 0) := by
  refine ⟨mul_nonneg hb.le (sq_nonneg eps), ?_⟩
  rw [mul_eq_zero, or_iff_right hb.ne', sq_eq_zero_iff]

theorem rp_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (KR c aR cb : K) (hK : 0 ≤ KR) (hc : 0 ≤ c) (ha : 0 ≤ aR) (hcb : 0 ≤ cb) :
    KR * c / (1 + aR * cb) ≤ KR * c := by
  have hd : 1 ≤ 1 + aR * cb := by nlinarith
  exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hK hc, mul_nonneg ha hcb])

end LangmuirHinshelwoodEleyRidealTemkinDubininRedlich
