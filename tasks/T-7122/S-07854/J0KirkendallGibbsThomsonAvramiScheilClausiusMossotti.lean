import Mathlib.Tactic

/-!
# Kirkendall, Gibbs-Thomson, Avrami, Scheil Equation, and Clausius-Mossotti

Five materials-science, phase-transformation, and dielectrics theorems:
1. Kirkendall marker drift (D_A - D_B) * g is positive iff D_A > D_B for g > 0.
2. Gibbs-Thomson curvature overpressure 2 * gam / r decreases strictly with radius r.
3. Avrami transformed fraction 1 - q lies in [0, 1] when 0 <= q <= 1.
4. Scheil solute redistribution c0 * k * w is strictly increasing in k for c0, w > 0.
5. Clausius-Mossotti factor (eps - 1) / (eps + 2) lies in [0, 1) for eps >= 1.
-/

namespace J0KirkendallGibbsThomsonAvramiScheilClausiusMossotti

/-- Kirkendall marker velocity factor (DA - DB) * g > 0 iff DB < DA for gradient g > 0. -/
theorem kirkendall_sign_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (DA DB g : K) (hg : 0 < g) :
    0 < (DA - DB) * g ↔ DB < DA :=
  ⟨fun h => by nlinarith, fun h => mul_pos (by linarith) hg⟩

/-- Gibbs-Thomson capillary pressure 2 * gam / r strictly decreases with radius r > 0. -/
theorem gibbs_thomson_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gam r1 r2 : K) (hg : 0 < gam) (hr1 : 0 < r1) (hlt : r1 < r2) :
    2 * gam / r2 < 2 * gam / r1 :=
  div_lt_div_of_pos_left (by linarith) hr1 hlt

/-- Avrami phase-transformation fraction 1 - q stays in [0, 1] for decay factor q in [0, 1]. -/
theorem avrami_fraction_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ 1 - q ∧ 1 - q ≤ 1 :=
  ⟨by linarith, by linarith⟩

/-- Scheil solidification solute term c0 * k * w grows strictly with partition coeff k. -/
theorem scheil_partition_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c0 k1 k2 w : K) (hc : 0 < c0) (hk : k1 < k2) (hw : 0 < w) :
    c0 * k1 * w < c0 * k2 * w :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk hc) hw

/-- Clausius-Mossotti dielectric factor (eps - 1) / (eps + 2) lies in [0, 1) for eps >= 1. -/
theorem clausius_mossotti_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (eps : K) (heps : 1 ≤ eps) :
    0 ≤ (eps - 1) / (eps + 2) ∧ (eps - 1) / (eps + 2) < 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end J0KirkendallGibbsThomsonAvramiScheilClausiusMossotti
