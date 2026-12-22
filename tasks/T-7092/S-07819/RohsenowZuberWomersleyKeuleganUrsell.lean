import Mathlib.Tactic

/-!
# Rohsenow Boiling, Zuber CHF, Womersley, Keulegan-Carpenter, and Ursell Number

Five boiling-heat-transfer, pulsatile-flow, and wave-hydrodynamics theorems:
1. Rohsenow latent-heat monotonicity.
2. Zuber CHF latent-heat additivity.
3. Womersley squared frequency monotonicity.
4. Keulegan-Carpenter positivity iff.
5. Ursell depth antitonicity.
-/

namespace RohsenowZuberWomersleyKeuleganUrsell

theorem rohsenow_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu h1 h2 : K) (hmu : 0 < mu) (hlt : h1 < h2) : mu * h1 < mu * h2 :=
  mul_lt_mul_of_pos_left hlt hmu

theorem zuber_add {K : Type*} [CommRing K] (c r h1 h2 : K) :
    c * (h1 + h2) * r = c * h1 * r + c * h2 * r := by
  ring

theorem womersley_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R om1 om2 nu : K) (hR : 0 < R) (hom : om1 < om2) (hnu : 0 < nu) :
    R ^ 2 * om1 / nu < R ^ 2 * om2 / nu :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hom (pow_pos hR 2)) hnu

theorem kc_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U T D : K) (hT : 0 < T) (hD : 0 < D) : 0 < U * T / D ↔ 0 < U :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (U * T) hD.ne'],
   fun hU => div_pos (mul_pos hU hT) hD⟩

theorem ursell_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H lam h1 h2 : K) (hH : 0 < H) (hlam : 0 < lam) (hh1 : 0 < h1) (hlt : h1 < h2) :
    H * lam ^ 2 / h2 ^ 3 < H * lam ^ 2 / h1 ^ 3 :=
  div_lt_div_of_pos_left (mul_pos hH (pow_pos hlam 2)) (pow_pos hh1 3)
    (pow_lt_pow_left₀ hlt hh1.le (by norm_num))

end RohsenowZuberWomersleyKeuleganUrsell
