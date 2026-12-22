import Mathlib.Tactic

/-!
# Chilton-Colburn, Dittus-Boelter, Sieder-Tate, Gnielinski, and Nusselt Film

Five convective-heat-transfer correlation theorems:
1. Chilton-Colburn analogy factor jH = St * Pr23 gives St = jH / Pr23.
2. Dittus-Boelter Nusselt correlation C * Re_p * Pr_q is positive for positive factors.
3. Sieder-Tate viscosity ratio mu_b / mu_w > 1 iff mu_w < mu_b (heating wall).
4. Gnielinski friction-factor numerator (f / 8) * (Re - 1000) * Pr > 0 for Re > 1000.
5. Nusselt film condensation coefficient h * L / k scales strictly with thermal conductivity inv.
-/

namespace J0ChiltonColburnDittusBoelterSiederTateGnielinskiNusselt

/-- Chilton-Colburn j-factor relation: jH = St * Pr23 yields St = jH / Pr23. -/
theorem chilton_colburn_solve {K : Type*} [Field K] (jH St Pr23 : K) (hP : Pr23 ≠ 0)
    (h : jH = St * Pr23) :
    St = jH / Pr23 := by
  rw [h, mul_div_cancel_right₀ _ hP]

/-- Dittus-Boelter Nusselt correlation C * Rep * Prq is strictly positive for positive factors. -/
theorem dittus_boelter_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C Rep Prq : K) (hC : 0 < C) (hR : 0 < Rep) (hP : 0 < Prq) :
    0 < C * Rep * Prq :=
  mul_pos (mul_pos hC hR) hP

/-- Sieder-Tate bulk-to-wall viscosity ratio exceeds 1 iff mu_w < mu_b. -/
theorem sieder_tate_ratio_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mub muw : K) (hw : 0 < muw) :
    1 < mub / muw ↔ muw < mub :=
  one_lt_div hw

/-- Gnielinski turbulent numerator (f / 8) * (Re - 1000) * Pr > 0 above Re = 1000. -/
theorem gnielinski_num_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f Re Pr : K) (hf : 0 < f) (hRe : 1000 < Re) (hPr : 0 < Pr) :
    0 < (f / 8) * (Re - 1000) * Pr :=
  mul_pos (mul_pos (div_pos hf (by norm_num)) (by linarith)) hPr

/-- Nusselt number h * L / k decreases strictly as fluid conductivity k increases. -/
theorem nusselt_cond_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h L k1 k2 : K) (hh : 0 < h) (hL : 0 < L) (hk1 : 0 < k1) (hlt : k1 < k2) :
    h * L / k2 < h * L / k1 :=
  div_lt_div_of_pos_left (mul_pos hh hL) hk1 hlt

end J0ChiltonColburnDittusBoelterSiederTateGnielinskiNusselt
