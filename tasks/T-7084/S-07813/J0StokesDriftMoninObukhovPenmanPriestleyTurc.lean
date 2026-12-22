import Mathlib.Tactic

/-!
# Stokes Drift, Monin-Obukhov, Penman-Monteith, Priestley-Taylor, and Turc

Five wave-drift, boundary-layer-meteorology, and evapotranspiration theorems:
1. Stokes drift speed omega * k * a^2 grows strictly with wave amplitude a >= 0.
2. Monin-Obukhov stability parameter z / L is positive iff L > 0 (stable stratification for z > 0).
3. Penman-Monteith denominator delta + gamma * (1 + rs / ra) is strictly positive.
4. Priestley-Taylor evapotranspiration alpha * w * Rn grows strictly with alpha.
5. Turc radiation factor (Rg + 50) * T / (T + 15) is strictly positive for Rg >= 0 and T > 0.
-/

namespace J0StokesDriftMoninObukhovPenmanPriestleyTurc

/-- Stokes drift velocity om * k * a^2 strictly increases with wave amplitude a >= 0. -/
theorem stokes_drift_amp_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (om k a1 a2 : K) (hom : 0 < om) (hk : 0 < k) (ha1 : 0 ≤ a1) (hlt : a1 < a2) :
    om * k * a1 ^ 2 < om * k * a2 ^ 2 :=
  mul_lt_mul_of_pos_left (by nlinarith) (mul_pos hom hk)

/-- Monin-Obukhov stability parameter z / L > 0 iff L > 0 for measurement height z > 0. -/
theorem monin_obukhov_stable_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z L : K) (hz : 0 < z) :
    0 < z / L ↔ 0 < L := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos hz.le hle]
  · intro hL; exact div_pos hz hL

/-- Penman-Monteith effective psychrometric denominator delta + gamma * (1 + rs / ra) > 0. -/
theorem penman_monteith_denom_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (del gam rs ra : K) (hd : 0 < del) (hg : 0 < gam) (hrs : 0 ≤ rs) (hra : 0 < ra) :
    0 < del + gam * (1 + rs / ra) := by
  have hr : 0 ≤ rs / ra := div_nonneg hrs hra.le
  nlinarith

/-- Priestley-Taylor ET rate alpha * w * Rn grows strictly with coefficient alpha. -/
theorem priestley_taylor_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a1 a2 w Rn : K) (hlt : a1 < a2) (hw : 0 < w) (hR : 0 < Rn) :
    a1 * w * Rn < a2 * w * Rn :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hw) hR

/-- Turc evapotranspiration factor (Rg + 50) * T / (T + 15) > 0 for Rg >= 0, T > 0. -/
theorem turc_factor_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Rg T : K) (hR : 0 ≤ Rg) (hT : 0 < T) :
    0 < (Rg + 50) * T / (T + 15) :=
  div_pos (mul_pos (by linarith) hT) (by linarith)

end J0StokesDriftMoninObukhovPenmanPriestleyTurc
