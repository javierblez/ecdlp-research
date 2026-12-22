import Mathlib.Tactic

/-!
# Boyle Law, Charles Law, Ideal Gas Law, Otto Cycle Efficiency, and Wien Law

Five thermodynamics and blackbody-radiation theorems:
1. Boyle isothermal law P1 * V1 = P2 * V2 implies compressing volume raises pressure.
2. Charles isobaric law V1 / T1 = V2 / T2 preserves proportional volume-temperature scaling.
3. Ideal gas law P * V = n * R * T: doubling temperature at fixed V doubles pressure.
4. Otto cycle efficiency 1 - 1 / r^(g - 1) lies in (0, 1) and improves with compression ratio r.
5. Wien displacement law lam * T = b gives strict inverse monotonicity lam2 < lam1 when T1 < T2.
-/

namespace J0BoyleCharlesIdealGasOttoWien

/-- Boyle law P1 * V1 = P2 * V2: compressing gas (V2 < V1) strictly raises pressure (P1 < P2). -/
theorem boyle_compression_raises_p {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p1 p2 v1 v2 : K) (hp1 : 0 < p1) (hv2 : 0 < v2)
    (hcomp : v2 < v1) (hboyle : p1 * v1 = p2 * v2) :
    p1 < p2 := by
  nlinarith

/-- Charles law V1 / T1 = V2 / T2 implies cross-multiplied V1 * T2 = V2 * T1. -/
theorem charles_cross_mul {K : Type*} [Field K] (v1 v2 t1 t2 : K)
    (h1 : t1 ≠ 0) (h2 : t2 ≠ 0) (hch : v1 / t1 = v2 / t2) :
    v1 * t2 = v2 * t1 := by
  have := (div_eq_div_iff h1 h2).mp hch
  exact this

/-- Ideal gas law: if P * V = n * R * T and P' * V = n * R * (c * T), then P' = c * P. -/
theorem ideal_gas_temp_scale {K : Type*} [Field K] (P P' V n R T c : K)
    (hV : V ≠ 0) (h1 : P * V = n * R * T) (h2 : P' * V = n * R * (c * T)) :
    P' = c * P := by
  have hmul : P' * V = (c * P) * V := by
    calc P' * V = n * R * (c * T) := h2
      _ = c * (n * R * T) := by ring
      _ = c * (P * V) := by rw [h1]
      _ = (c * P) * V := by ring
  exact mul_right_cancel₀ hV hmul

/-- Otto cycle efficiency 1 - 1 / r^k lies in (0, 1) and increases strictly with ratio r > 1. -/
theorem otto_efficiency_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (k : ℕ) (hk : 1 ≤ k) (h1 : 1 < r1) (hlt : r1 < r2) :
    0 < 1 - 1 / r1 ^ k ∧ 1 - 1 / r1 ^ k < 1 - 1 / r2 ^ k ∧ 1 - 1 / r2 ^ k < 1 := by
  have hp1 : 1 < r1 ^ k := one_lt_pow₀ h1 (by omega)
  have hltp : r1 ^ k < r2 ^ k := pow_lt_pow_left₀ hlt (by linarith) (by omega)
  have hpos1 : 0 < r1 ^ k := by linarith
  have hpos2 : 0 < r2 ^ k := by linarith
  exact ⟨by linarith [(div_lt_one hpos1).mpr hp1],
    by linarith [div_lt_div_of_pos_left one_pos hpos1 hltp],
    by linarith [div_pos one_pos hpos2]⟩

/-- Wien displacement law l * T = b: hotter blackbody (T1 < T2) peaks at shorter wavelength. -/
theorem wien_hotter_shorter {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (l1 l2 t1 t2 : K) (hl1 : 0 < l1) (ht2 : 0 < t2) (hhot : t1 < t2)
    (hwien : l1 * t1 = l2 * t2) :
    l2 < l1 := by
  nlinarith

end J0BoyleCharlesIdealGasOttoWien
