import Mathlib.Tactic

/-!
# Clapeyron Slope, Antoine Equation, Raoult Law, Henry Law, and Dalton Law

Five chemical-thermodynamics and phase-equilibrium theorems:
1. Clapeyron slope positivity iff.
2. Antoine denominator antitonicity.
3. Raoult binary vapor-pressure bounds.
4. Henry gas-solubility linearity.
5. Dalton partial-pressure fractions sum to 1.
-/

namespace ClapeyronAntoineRaoultHenryDalton

theorem clapeyron_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L T dV : K) (hL : 0 < L) (hT : 0 < T) :
    0 < L / (T * dV) ↔ 0 < dV := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos hL.le (mul_nonpos_of_nonneg_of_nonpos hT.le hle)]
  · intro hdV
    exact div_pos hL (mul_pos hT hdV)

theorem antoine_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C T1 T2 : K) (hB : 0 < B) (h1 : 0 < C + T1) (hlt : T1 < T2) :
    B / (C + T2) < B / (C + T1) :=
  div_lt_div_of_pos_left hB h1 (by linarith)

theorem raoult_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x p1 p2 : K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hp : p2 ≤ p1) :
    p2 ≤ x * p1 + (1 - x) * p2 ∧ x * p1 + (1 - x) * p2 ≤ p1 :=
  ⟨by nlinarith, by nlinarith⟩

theorem henry_linear {K : Type*} [CommRing K] (kH P1 P2 a : K) :
    kH * (P1 + a * P2) = kH * P1 + a * (kH * P2) ∧ kH * 0 = 0 :=
  ⟨by ring, by ring⟩

theorem dalton_sum_one {ι K : Type*} [Field K] (s : Finset ι) (p : ι → K)
    (hP : ∑ i ∈ s, p i ≠ 0) :
    ∑ i ∈ s, p i / (∑ j ∈ s, p j) = 1 := by
  rw [← Finset.sum_div, div_self hP]

end ClapeyronAntoineRaoultHenryDalton
