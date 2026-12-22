import Mathlib.Tactic

/-!
# Langmuir-Hinshelwood, Eley-Rideal, Temkin, Dubinin-Radushkevich, and Redlich-Peterson

Five heterogeneous-catalysis and adsorption-isotherm theorems:
1. Langmuir-Hinshelwood dual-site denominator (1 + K_A * p_A + K_B * p_B)^2 >= 1.
2. Eley-Rideal rate k * K * p_A * p_B / (1 + K * p_A) lies strictly below k * p_B.
3. Temkin isotherm B * (a - b) vanishes iff a = b for B != 0.
4. Dubinin-Radushkevich Polanyi potential squared e^2 >= 0 vanishes iff e = 0.
5. Redlich-Peterson isotherm K_R * c / (1 + a_R * c^b) is bounded above by K_R * c.
-/

namespace J0LangmuirHinshelwoodEleyRidealTemkinDubininRedlich

/-- Langmuir-Hinshelwood denominator squared is at least 1 for nonnegative coverages. -/
theorem langmuir_hinshelwood_denom {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (KA pA KB pB : K) (hA : 0 ≤ KA * pA) (hB : 0 ≤ KB * pB) :
    1 ≤ (1 + KA * pA + KB * pB) ^ 2 := by
  nlinarith

/-- Eley-Rideal catalytic rate k * Ka * pA * pB / (1 + Ka * pA) < k * pB. -/
theorem eley_rideal_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k Ka pA pB : K) (hk : 0 < k) (hKa : 0 ≤ Ka) (hpA : 0 ≤ pA) (hpB : 0 < pB) :
    k * Ka * pA * pB / (1 + Ka * pA) < k * pB := by
  have hd : 0 < 1 + Ka * pA := by nlinarith
  rw [div_lt_iff₀ hd]
  nlinarith

/-- Temkin heat-of-adsorption drop B * (a - b) vanishes iff a = b when B != 0. -/
theorem temkin_zero_iff {K : Type*} [CommRing K] [IsDomain K] (B a b : K) (hB : B ≠ 0) :
    B * (a - b) = 0 ↔ a = b := by
  rw [mul_eq_zero, or_iff_right hB, sub_eq_zero]

/-- Dubinin-Radushkevich micropore energy term beta * eps^2 >= 0 vanishes iff eps = 0. -/
theorem dubinin_radushkevich_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta eps : K) (hb : 0 < beta) :
    0 ≤ beta * eps ^ 2 ∧ (beta * eps ^ 2 = 0 ↔ eps = 0) := by
  refine ⟨mul_nonneg hb.le (sq_nonneg eps), ?_⟩
  rw [mul_eq_zero, or_iff_right hb.ne', sq_eq_zero_iff]

/-- Redlich-Peterson isotherm KR * c / (1 + aR * cb) <= KR * c for nonnegative parameters. -/
theorem redlich_peterson_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (KR c aR cb : K) (hK : 0 ≤ KR) (hc : 0 ≤ c) (ha : 0 ≤ aR) (hcb : 0 ≤ cb) :
    KR * c / (1 + aR * cb) ≤ KR * c := by
  have hd : 1 ≤ 1 + aR * cb := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hK hc, mul_nonneg ha hcb]

end J0LangmuirHinshelwoodEleyRidealTemkinDubininRedlich
