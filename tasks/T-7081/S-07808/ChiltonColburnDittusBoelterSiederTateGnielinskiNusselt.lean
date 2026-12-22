import Mathlib.Tactic

/-!
# Chilton-Colburn, Dittus-Boelter, Sieder-Tate, Gnielinski, and Nusselt Film

Five convective-heat-transfer correlation theorems:
1. Chilton-Colburn j-factor inversion.
2. Dittus-Boelter correlation positivity.
3. Sieder-Tate viscosity ratio threshold iff.
4. Gnielinski turbulent numerator positivity.
5. Nusselt film conductivity antitonicity.
-/

namespace ChiltonColburnDittusBoelterSiederTateGnielinskiNusselt

theorem cc_solve {K : Type*} [Field K] (jH St Pr23 : K) (hP : Pr23 ≠ 0)
    (h : jH = St * Pr23) : St = jH / Pr23 := by
  rw [h, mul_div_cancel_right₀ _ hP]

theorem db_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C Rep Prq : K) (hC : 0 < C) (hR : 0 < Rep) (hP : 0 < Prq) :
    0 < C * Rep * Prq :=
  mul_pos (mul_pos hC hR) hP

theorem st_ratio_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mub muw : K) (hw : 0 < muw) : 1 < mub / muw ↔ muw < mub :=
  one_lt_div hw

theorem gnielinski_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f Re Pr : K) (hf : 0 < f) (hRe : 1000 < Re) (hPr : 0 < Pr) :
    0 < (f / 8) * (Re - 1000) * Pr :=
  mul_pos (mul_pos (div_pos hf (by norm_num)) (by linarith)) hPr

theorem nusselt_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h L k1 k2 : K) (hh : 0 < h) (hL : 0 < L) (hk1 : 0 < k1) (hlt : k1 < k2) :
    h * L / k2 < h * L / k1 :=
  div_lt_div_of_pos_left (mul_pos hh hL) hk1 hlt

end ChiltonColburnDittusBoelterSiederTateGnielinskiNusselt
