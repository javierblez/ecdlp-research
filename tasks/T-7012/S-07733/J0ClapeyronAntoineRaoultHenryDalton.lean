import Mathlib.Tactic

/-!
# Clapeyron Slope, Antoine Equation, Raoult Law, Henry Law, and Dalton Law

Five chemical-thermodynamics and phase-equilibrium theorems:
1. Clapeyron coexistence slope L / (T * dV) > 0 iff dV > 0 for positive L and T.
2. Antoine exponent denominator B / (C + T) decreases strictly with temperature T.
3. Raoult law total vapor pressure x * p1 + (1 - x) * p2 lies between min(p1,p2) and max(p1,p2).
4. Henry gas solubility c = kH * P is additive and homogeneous in partial pressure P.
5. Dalton law total pressure equals sum of partial pressures and mole fractions x_i = p_i / P sum to 1.
-/

namespace J0ClapeyronAntoineRaoultHenryDalton

/-- Clapeyron phase-boundary slope L / (T * dV) is positive iff volume change dV > 0. -/
theorem clapeyron_slope_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L T dV : K) (hL : 0 < L) (hT : 0 < T) :
    0 < L / (T * dV) ↔ 0 < dV := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hden : T * dV ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.le hle
    have : L / (T * dV) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hL.le hden
    linarith
  · intro hdV
    exact div_pos hL (mul_pos hT hdV)

/-- Antoine vapor-pressure term B / (C + T) strictly decreases as T increases (when C + T1 > 0). -/
theorem antoine_denom_antitone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C T1 T2 : K) (hB : 0 < B) (h1 : 0 < C + T1) (hlt : T1 < T2) :
    B / (C + T2) < B / (C + T1) :=
  div_lt_div_of_pos_left hB h1 (by linarith)

/-- Raoult ideal binary vapor pressure x * p1 + (1 - x) * p2 lies in [p2, p1] when p2 <= p1. -/
theorem raoult_binary_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x p1 p2 : K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hp : p2 ≤ p1) :
    p2 ≤ x * p1 + (1 - x) * p2 ∧ x * p1 + (1 - x) * p2 ≤ p1 :=
  ⟨by nlinarith, by nlinarith⟩

/-- Henry solubility kH * P is linear in partial pressure P and vanishes at P = 0. -/
theorem henry_law_linear {K : Type*} [CommRing K] (kH P1 P2 a : K) :
    kH * (P1 + a * P2) = kH * P1 + a * (kH * P2) ∧ kH * 0 = 0 :=
  ⟨by ring, by ring⟩

/-- Dalton partial-pressure fractions sum to 1 whenever total pressure P = sum p_i != 0. -/
theorem dalton_fractions_sum_one {ι K : Type*} [Field K] (s : Finset ι) (p : ι → K)
    (hP : ∑ i ∈ s, p i ≠ 0) :
    ∑ i ∈ s, p i / (∑ j ∈ s, p j) = 1 := by
  rw [← Finset.sum_div, div_self hP]

end J0ClapeyronAntoineRaoultHenryDalton
