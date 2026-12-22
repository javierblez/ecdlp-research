import Mathlib.Tactic

/-!
# Boyle Law, Charles Law, Ideal Gas Law, Otto Cycle Efficiency, and Wien Law

Five thermodynamics and blackbody-radiation theorems:
1. Boyle compression raises pressure strictly.
2. Charles law cross-multiplication identity.
3. Ideal gas temperature scaling.
4. Otto cycle efficiency bounds and monotonicity.
5. Wien displacement hotter implies shorter wavelength.
-/

namespace BoyleCharlesIdealGasOttoWien

theorem boyle_compress {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p1 p2 v1 v2 : K) (hp1 : 0 < p1) (hv2 : 0 < v2)
    (hcomp : v2 < v1) (hboyle : p1 * v1 = p2 * v2) : p1 < p2 := by
  nlinarith

theorem charles_ratio {K : Type*} [Field K] (v1 v2 t1 t2 : K)
    (h1 : t1 ≠ 0) (h2 : t2 ≠ 0) (hch : v1 / t1 = v2 / t2) : v1 * t2 = v2 * t1 :=
  (div_eq_div_iff h1 h2).mp hch

theorem ideal_gas_scale {K : Type*} [Field K] (P P' V n R T c : K)
    (hV : V ≠ 0) (h1 : P * V = n * R * T) (h2 : P' * V = n * R * (c * T)) :
    P' = c * P := by
  exact mul_right_cancel₀ hV (by linear_combination h2 - c * h1)

theorem otto_eff_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (k : ℕ) (hk : 1 ≤ k) (h1 : 1 < r1) (hlt : r1 < r2) :
    0 < 1 - 1 / r1 ^ k ∧ 1 - 1 / r1 ^ k < 1 - 1 / r2 ^ k ∧ 1 - 1 / r2 ^ k < 1 := by
  have hp1 : 1 < r1 ^ k := one_lt_pow₀ h1 (by omega)
  have hltp : r1 ^ k < r2 ^ k := pow_lt_pow_left₀ hlt (by linarith) (by omega)
  exact ⟨by linarith [(div_lt_one (by linarith : 0 < r1 ^ k)).mpr hp1],
    by linarith [div_lt_div_of_pos_left one_pos (by linarith : 0 < r1 ^ k) hltp],
    by linarith [div_pos one_pos (by linarith : 0 < r2 ^ k)]⟩

theorem wien_shift {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (l1 l2 t1 t2 : K) (hl1 : 0 < l1) (ht2 : 0 < t2) (hhot : t1 < t2)
    (hwien : l1 * t1 = l2 * t2) : l2 < l1 := by
  nlinarith

end BoyleCharlesIdealGasOttoWien
