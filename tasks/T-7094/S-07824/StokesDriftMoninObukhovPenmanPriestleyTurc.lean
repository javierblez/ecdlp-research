import Mathlib.Tactic

/-!
# Stokes Drift, Monin-Obukhov, Penman-Monteith, Priestley-Taylor, and Turc

Five wave-drift, boundary-layer-meteorology, and evapotranspiration theorems:
1. Stokes drift amplitude monotonicity.
2. Monin-Obukhov stability sign iff.
3. Penman-Monteith denominator positivity.
4. Priestley-Taylor coefficient monotonicity.
5. Turc radiation factor positivity.
-/

namespace StokesDriftMoninObukhovPenmanPriestleyTurc

theorem stokes_drift_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (om k a1 a2 : K) (hom : 0 < om) (hk : 0 < k) (ha1 : 0 ≤ a1) (hlt : a1 < a2) :
    om * k * a1 ^ 2 < om * k * a2 ^ 2 :=
  mul_lt_mul_of_pos_left (by nlinarith) (mul_pos hom hk)

theorem mo_stable_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z L : K) (hz : 0 < z) : 0 < z / L ↔ 0 < L := by
  constructor
  · intro h; by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos hz.le hle]
  · intro hL; exact div_pos hz hL

theorem penman_denom_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (del gam rs ra : K) (hd : 0 < del) (hg : 0 < gam) (hrs : 0 ≤ rs) (hra : 0 < ra) :
    0 < del + gam * (1 + rs / ra) := by
  nlinarith [div_nonneg hrs hra.le]

theorem pt_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a1 a2 w Rn : K) (hlt : a1 < a2) (hw : 0 < w) (hR : 0 < Rn) :
    a1 * w * Rn < a2 * w * Rn :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hw) hR

theorem turc_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Rg T : K) (hR : 0 ≤ Rg) (hT : 0 < T) :
    0 < (Rg + 50) * T / (T + 15) :=
  div_pos (mul_pos (by linarith) hT) (by linarith)

end StokesDriftMoninObukhovPenmanPriestleyTurc
