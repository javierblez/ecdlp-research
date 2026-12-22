import Mathlib.Tactic

/-!
# Thornthwaite, Hargreaves, SCS Curve Number, Green-Ampt, and van Genuchten

Five hydrology, evapotranspiration, and vadose-zone-soil theorems:
1. Thornthwaite cubed heat-index monotonicity.
2. Hargreaves temperature range nonnegativity iff.
3. SCS curve-number runoff bounds.
4. Green-Ampt infiltration exceeds saturated conductivity.
5. van Genuchten retention factor bounds.
-/

namespace ThornthwaiteHargreavesScsCurveGreenAmptVanGenuchten

theorem thornthwaite_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T1 T2 : K) (h1 : 0 ≤ T1) (hlt : T1 < T2) : (T1 / 5) ^ 3 < (T2 / 5) ^ 3 :=
  pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt (by norm_num))
    (div_nonneg h1 (by norm_num)) (by norm_num)

theorem hargreaves_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (Tmax Tmin : K) : 0 ≤ Tmax - Tmin ↔ Tmin ≤ Tmax :=
  ⟨fun h => by linarith, fun h => by linarith⟩

theorem scs_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P Ia S : K) (hPI : Ia ≤ P) (hS : 0 < S) :
    0 ≤ (P - Ia) ^ 2 / (P - Ia + S) ∧ (P - Ia) ^ 2 / (P - Ia + S) ≤ P - Ia := by
  have hd : 0 < P - Ia + S := by linarith
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_iff₀ hd).mpr (by nlinarith)⟩

theorem green_ampt_gt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ks dPsi F : K) (hK : 0 < Ks) (hd : 0 < dPsi) (hF : 0 < F) :
    Ks < Ks * (1 + dPsi / F) := by
  nlinarith [div_pos hd hF]

theorem vg_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (m : ℕ) (hx : 0 ≤ x) :
    0 < 1 / (1 + x) ^ m ∧ 1 / (1 + x) ^ m ≤ 1 := by
  have h1 : 1 ≤ (1 + x) ^ m := one_le_pow₀ (by linarith)
  exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr h1⟩

end ThornthwaiteHargreavesScsCurveGreenAmptVanGenuchten
