import Mathlib.Tactic

/-!
# Hall-Petch, Basquin Fatigue, Goodman, Soderberg, and Gerber Diagrams

Five metallurgy and mechanical-fatigue design theorems:
1. Hall-Petch yield stress monotonicity.
2. Basquin fatigue positivity and homogeneity.
3. Goodman allowable stress amplitude bound.
4. Soderberg dominance over Goodman.
5. Gerber parabolic margin bounds.
-/

namespace HallPetchBasquinGoodmanSoderbergGerber

theorem hall_petch_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s0 k g1 g2 : K) (hk : 0 < k) (hlt : g1 < g2) : s0 + k * g1 < s0 + k * g2 := by
  nlinarith

theorem basquin_lin {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (sf f a : K) (hs : 0 < sf) (hf : 0 < f) :
    0 < sf * f ∧ (a * sf) * f = a * (sf * f) :=
  ⟨mul_pos hs hf, by ring⟩

theorem goodman_bnd {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sa se sm su : K) (hse : 0 < se) (h : sa / se + sm / su ≤ 1) :
    sa ≤ se * (1 - sm / su) := by
  have h2 := (div_le_iff₀ hse).mp (by linarith : sa / se ≤ 1 - sm / su)
  linarith

theorem soderberg_gt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sa se sm sy su : K) (hsm : 0 < sm) (hsy : 0 < sy) (hlt : sy < su) :
    sa / se + sm / su < sa / se + sm / sy := by
  linarith [div_lt_div_of_pos_left hsm hsy hlt]

theorem gerber_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sm su : K) (h0 : 0 ≤ sm) (hle : sm ≤ su) (hsu : 0 < su) :
    0 ≤ 1 - (sm / su) ^ 2 ∧ 1 - (sm / su) ^ 2 ≤ 1 := by
  have hr0 : 0 ≤ sm / su := div_nonneg h0 hsu.le
  have hr1 : sm / su ≤ 1 := (div_le_one hsu).mpr hle
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (sm / su)]⟩

end HallPetchBasquinGoodmanSoderbergGerber
