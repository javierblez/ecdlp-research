import Mathlib.Tactic

/-!
# Amagat Law, Gay-Lussac Law, van der Waals, Redlich-Kwong, and Virial Expansion

Five real-gas and equation-of-state theorems:
1. Amagat volume fractions sum to 1.
2. Gay-Lussac isochoric cross-product identity.
3. van der Waals attractive correction positivity.
4. Redlich-Kwong volume antitonicity.
5. Virial ideal-gas condition iff.
-/

namespace AmagatGayLussacVanDerWaalsRedlichKwongVirial

theorem amagat_sum_one {ι K : Type*} [Field K] (s : Finset ι) (v : ι → K)
    (hV : ∑ i ∈ s, v i ≠ 0) :
    ∑ i ∈ s, v i / (∑ j ∈ s, v j) = 1 := by
  rw [← Finset.sum_div, div_self hV]

theorem gay_lussac_eq {K : Type*} [Field K] (P1 P2 T1 T2 : K)
    (hT1 : T1 ≠ 0) (hT2 : T2 ≠ 0) (h : P1 / T1 = P2 / T2) :
    P1 * T2 = P2 * T1 := by
  field_simp [hT1, hT2] at h
  linear_combination h

theorem vdw_corr_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P a V : K) (ha : 0 < a) (hV : V ≠ 0) :
    P < P + a / V ^ 2 := by
  linarith [div_pos ha (sq_pos_of_ne_zero hV)]

theorem rk_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b V1 V2 : K) (ha : 0 < a) (hb : 0 ≤ b) (hV1 : 0 < V1) (hlt : V1 < V2) :
    a / (V2 * (V2 + b)) < a / (V1 * (V1 + b)) :=
  div_lt_div_of_pos_left ha (mul_pos hV1 (by linarith)) (by nlinarith)

theorem virial_iff {K : Type*} [Field K] (B C V : K) (hV : V ≠ 0) :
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

end AmagatGayLussacVanDerWaalsRedlichKwongVirial
