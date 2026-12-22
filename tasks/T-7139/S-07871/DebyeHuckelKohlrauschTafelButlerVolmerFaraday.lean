import Mathlib.Tactic

/-!
# Debye-Huckel, Kohlrausch, Tafel Equation, Butler-Volmer, and Faraday Electrolysis

Five electrochemistry and electrolyte-solution theorems:
1. Debye-Huckel ionic strength nonnegativity.
2. Kohlrausch dilution law antitonicity.
3. Tafel overpotential slope monotonicity.
4. Butler-Volmer equilibrium iff.
5. Faraday electrolysis mass linearity.
-/

namespace DebyeHuckelKohlrauschTafelButlerVolmerFaraday

theorem dh_nonneg {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (c z : ι → K) (hc : ∀ i ∈ s, 0 ≤ c i) :
    0 ≤ (∑ i ∈ s, c i * z i ^ 2) / 2 :=
  div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)) (by norm_num)

theorem kohlrausch_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L0 Kc r1 r2 : K) (hK : 0 < Kc) (hlt : r1 < r2) : L0 - Kc * r2 < L0 - Kc * r1 := by
  nlinarith

theorem tafel_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b l1 l2 : K) (hb : 0 < b) (hlt : l1 < l2) : a + b * l1 < a + b * l2 := by
  nlinarith

theorem bv_eq_iff {K : Type*} [CommRing K] [IsDomain K] (i0 ea ec : K) (hi : i0 ≠ 0) :
    i0 * (ea - ec) = 0 ↔ ea = ec := by
  rw [mul_eq_zero, or_iff_right hi, sub_eq_zero]

theorem faraday_lin {K : Type*} [Field K] (M Q1 Q2 n F a : K) :
    M * (Q1 + a * Q2) / (n * F) = M * Q1 / (n * F) + a * (M * Q2 / (n * F)) := by
  ring

end DebyeHuckelKohlrauschTafelButlerVolmerFaraday
