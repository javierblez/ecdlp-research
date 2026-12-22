import Mathlib.Tactic

/-!
# Kirkendall, Gibbs-Thomson, Avrami, Scheil Equation, and Clausius-Mossotti

Five materials-science, phase-transformation, and dielectrics theorems:
1. Kirkendall drift sign iff.
2. Gibbs-Thomson curvature pressure antitonicity.
3. Avrami transformed fraction bounds.
4. Scheil solute partition monotonicity.
5. Clausius-Mossotti dielectric factor bounds.
-/

namespace KirkendallGibbsThomsonAvramiScheilClausiusMossotti

theorem kirkendall_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (DA DB g : K) (hg : 0 < g) : 0 < (DA - DB) * g ↔ DB < DA :=
  ⟨fun h => by nlinarith, fun h => mul_pos (by linarith) hg⟩

theorem gt_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gam r1 r2 : K) (hg : 0 < gam) (hr1 : 0 < r1) (hlt : r1 < r2) :
    2 * gam / r2 < 2 * gam / r1 :=
  div_lt_div_of_pos_left (by linarith) hr1 hlt

theorem avrami_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ 1 - q ∧ 1 - q ≤ 1 :=
  ⟨by linarith, by linarith⟩

theorem scheil_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c0 k1 k2 w : K) (hc : 0 < c0) (hk : k1 < k2) (hw : 0 < w) :
    c0 * k1 * w < c0 * k2 * w :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk hc) hw

theorem cm_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (eps : K) (heps : 1 ≤ eps) :
    0 ≤ (eps - 1) / (eps + 2) ∧ (eps - 1) / (eps + 2) < 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end KirkendallGibbsThomsonAvramiScheilClausiusMossotti
