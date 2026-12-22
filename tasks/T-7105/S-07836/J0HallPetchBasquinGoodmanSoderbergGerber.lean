import Mathlib.Tactic

/-!
# Hall-Petch, Basquin Fatigue, Goodman, Soderberg, and Gerber Diagrams

Five metallurgy and mechanical-fatigue design theorems:
1. Hall-Petch yield stress s0 + k * inv_sqrt_d strictly rises as grain-size term rises.
2. Basquin fatigue stress sa = sf * N_b is strictly additive in stress-life factor.
3. Goodman mean-stress criterion sa / se + sm / su <= 1 bounds allowable stress amplitude.
4. Soderberg criterion is strictly more conservative than Goodman when sy < su and sm > 0.
5. Gerber parabolic term 1 - (sm / su)^2 lies in [0, 1] when 0 <= sm <= su.
-/

namespace J0HallPetchBasquinGoodmanSoderbergGerber

/-- Hall-Petch strengthening s0 + k * g grows strictly with inverse-root grain size g. -/
theorem hall_petch_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s0 k g1 g2 : K) (hk : 0 < k) (hlt : g1 < g2) :
    s0 + k * g1 < s0 + k * g2 := by
  nlinarith

/-- Basquin amplitude relation sf * f is strictly positive and homogeneous in sf. -/
theorem basquin_linear {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (sf f a : K) (hs : 0 < sf) (hf : 0 < f) :
    0 < sf * f ∧ (a * sf) * f = a * (sf * f) :=
  ⟨mul_pos hs hf, by ring⟩

/-- Goodman fatigue criterion sa / se + sm / su <= 1 yields sa <= se * (1 - sm / su). -/
theorem goodman_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sa se sm su : K) (hse : 0 < se) (h : sa / se + sm / su ≤ 1) :
    sa ≤ se * (1 - sm / su) := by
  have h1 : sa / se ≤ 1 - sm / su := by linarith
  have h2 := (div_le_iff₀ hse).mp h1
  linarith

/-- Soderberg dominates Goodman: for sy < su and sm > 0, sm / su < sm / sy. -/
theorem soderberg_more_conservative {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sa se sm sy su : K) (hsm : 0 < sm) (hsy : 0 < sy) (hlt : sy < su) :
    sa / se + sm / su < sa / se + sm / sy := by
  linarith [div_lt_div_of_pos_left hsm hsy hlt]

/-- Gerber parabolic margin 1 - (sm / su)^2 lies in [0, 1] for 0 <= sm <= su. -/
theorem gerber_margin_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sm su : K) (h0 : 0 ≤ sm) (hle : sm ≤ su) (hsu : 0 < su) :
    0 ≤ 1 - (sm / su) ^ 2 ∧ 1 - (sm / su) ^ 2 ≤ 1 := by
  have hr0 : 0 ≤ sm / su := div_nonneg h0 hsu.le
  have hr1 : sm / su ≤ 1 := (div_le_one hsu).mpr hle
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (sm / su)]⟩

end J0HallPetchBasquinGoodmanSoderbergGerber
