import Mathlib.Tactic

/-!
# Thornthwaite, Hargreaves, SCS Curve Number, Green-Ampt, and van Genuchten

Five hydrology, evapotranspiration, and vadose-zone-soil theorems:
1. Thornthwaite heat index term (T / 5) ^ 1.5 squared surrogate (T / 5)^3 grows strictly with T >= 0.
2. Hargreaves temperature-range factor Tmax - Tmin >= 0 iff Tmin <= Tmax.
3. SCS curve-number runoff (P - Ia)^2 / (P - Ia + S) lies in [0, P - Ia] when P >= Ia and S > 0.
4. Green-Ampt infiltration rate K_s * (1 + dPsi / F) exceeds saturated conductivity K_s.
5. van Genuchten effective saturation (Se_top) / (1 + x)^m lies in (0, 1] for x >= 0.
-/

namespace J0ThornthwaiteHargreavesScsCurveGreenAmptVanGenuchten

/-- Thornthwaite cubed heat-index term (T / 5)^3 grows strictly with temperature T >= 0. -/
theorem thornthwaite_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T1 T2 : K) (h1 : 0 ≤ T1) (hlt : T1 < T2) :
    (T1 / 5) ^ 3 < (T2 / 5) ^ 3 :=
  pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt (by norm_num))
    (div_nonneg h1 (by norm_num)) (by norm_num)

/-- Hargreaves diurnal temperature range Tmax - Tmin >= 0 iff Tmin <= Tmax. -/
theorem hargreaves_range_nonneg_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (Tmax Tmin : K) :
    0 ≤ Tmax - Tmin ↔ Tmin ≤ Tmax :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- SCS curve-number runoff Q = (P - Ia)^2 / (P - Ia + S) satisfies 0 <= Q <= P - Ia. -/
theorem scs_runoff_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P Ia S : K) (hPI : Ia ≤ P) (hS : 0 < S) :
    0 ≤ (P - Ia) ^ 2 / (P - Ia + S) ∧ (P - Ia) ^ 2 / (P - Ia + S) ≤ P - Ia := by
  have hd : 0 < P - Ia + S := by linarith
  refine ⟨div_nonneg (sq_nonneg _) hd.le, ?_⟩
  rw [div_le_iff₀ hd]
  nlinarith

/-- Green-Ampt infiltration rate Ks * (1 + dPsi / F) exceeds Ks for positive Ks, dPsi, F. -/
theorem green_ampt_gt_ks {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ks dPsi F : K) (hK : 0 < Ks) (hd : 0 < dPsi) (hF : 0 < F) :
    Ks < Ks * (1 + dPsi / F) := by
  nlinarith [div_pos hd hF]

/-- van Genuchten retention factor 1 / (1 + x)^m lies in (0, 1] for x >= 0 and any m : Nat. -/
theorem van_genuchten_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (m : ℕ) (hx : 0 ≤ x) :
    0 < 1 / (1 + x) ^ m ∧ 1 / (1 + x) ^ m ≤ 1 := by
  have h1 : 1 ≤ (1 + x) ^ m := one_le_pow₀ (by linarith)
  exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr h1⟩

end J0ThornthwaiteHargreavesScsCurveGreenAmptVanGenuchten
