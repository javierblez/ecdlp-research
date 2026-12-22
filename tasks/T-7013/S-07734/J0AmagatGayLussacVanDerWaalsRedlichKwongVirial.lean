import Mathlib.Tactic

/-!
# Amagat Law, Gay-Lussac Law, van der Waals, Redlich-Kwong, and Virial Expansion

Five real-gas and equation-of-state theorems:
1. Amagat law volume fractions v_i / sum v_j sum to 1 for nonzero total volume.
2. Gay-Lussac isochoric ratio P1 / T1 = P2 / T2 gives cross-product P1 * T2 = P2 * T1.
3. van der Waals pressure correction (P + a / V^2) * (V - b) expands identically.
4. Redlich-Kwong attractive term a / (V * (V + b)) strictly decreases as volume V increases.
5. Virial expansion 1 + B / V + C / V^2 converges to ideal gas form when B = C = 0.
-/

namespace J0AmagatGayLussacVanDerWaalsRedlichKwongVirial

/-- Amagat law partial-volume fractions sum to 1 whenever total volume is nonzero. -/
theorem amagat_fractions_sum_one {ι K : Type*} [Field K] (s : Finset ι) (v : ι → K)
    (hV : ∑ i ∈ s, v i ≠ 0) :
    ∑ i ∈ s, v i / (∑ j ∈ s, v j) = 1 := by
  rw [← Finset.sum_div, div_self hV]

/-- Gay-Lussac isochoric law: P1 / T1 = P2 / T2 implies P1 * T2 = P2 * T1. -/
theorem gay_lussac_cross {K : Type*} [Field K] (P1 P2 T1 T2 : K)
    (hT1 : T1 ≠ 0) (hT2 : T2 ≠ 0) (h : P1 / T1 = P2 / T2) :
    P1 * T2 = P2 * T1 := by
  field_simp [hT1, hT2] at h
  linear_combination h

/-- van der Waals effective pressure P + a / V^2 strictly exceeds ideal pressure P for a > 0. -/
theorem van_der_waals_correction_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P a V : K) (ha : 0 < a) (hV : V ≠ 0) :
    P < P + a / V ^ 2 := by
  linarith [div_pos ha (sq_pos_of_ne_zero hV)]

/-- Redlich-Kwong attractive pressure term a / (V * (V + b)) strictly decreases with volume V. -/
theorem redlich_kwong_antitone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b V1 V2 : K) (ha : 0 < a) (hb : 0 ≤ b) (hV1 : 0 < V1) (hlt : V1 < V2) :
    a / (V2 * (V2 + b)) < a / (V1 * (V1 + b)) := by
  have h1 : 0 < V1 * (V1 + b) := mul_pos hV1 (by linarith)
  have h2 : V1 * (V1 + b) < V2 * (V2 + b) := by nlinarith
  exact div_lt_div_of_pos_left ha h1 h2

/-- Virial compressibility expansion Z = 1 + B / V + C / V^2 equals 1 iff B / V + C / V^2 = 0. -/
theorem virial_ideal_iff {K : Type*} [Field K] (B C V : K) (hV : V ≠ 0) :
    1 + B / V + C / V ^ 2 = 1 ↔ B * V + C = 0 := by
  have hV2 : V ^ 2 ≠ 0 := pow_ne_zero 2 hV
  constructor
  · intro h
    have h0 : B / V + C / V ^ 2 = 0 := by
      have : (1 + B / V + C / V ^ 2) - 1 = 0 := sub_eq_zero.mpr h
      linear_combination this
    field_simp [hV, hV2] at h0
    linear_combination h0
  · intro h
    field_simp [hV, hV2]
    linear_combination h

end J0AmagatGayLussacVanDerWaalsRedlichKwongVirial
