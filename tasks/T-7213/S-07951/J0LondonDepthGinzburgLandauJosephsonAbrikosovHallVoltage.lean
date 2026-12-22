import Mathlib.Tactic

/-!
# London Depth, Ginzburg-Landau, Josephson, Abrikosov Vortex, and Hall Voltage

Five superconductivity and magnetotransport theorems:
1. London penetration depth squared m / (mu0 * ns * q^2) decreases strictly with density ns.
2. Ginzburg-Landau parameter kappa = lam / xi characterizes type-II iff xi < lam.
3. Josephson energy Ej * (1 - c) lies in [0, 2 * Ej] for Ej >= 0 and |c| <= 1.
4. Abrikosov flux quantum n * (h / (2 * e)) is strictly additive in vortex winding n.
5. Hall voltage I * B / (n * e * t) grows strictly with magnetic field B.
-/

namespace J0LondonDepthGinzburgLandauJosephsonAbrikosovHallVoltage

/-- London squared depth m / (mu0 * ns * q^2) decreases strictly with superfluid density ns. -/
theorem london_depth_density_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m mu0 n1 n2 q : K) (hm : 0 < m) (hmu : 0 < mu0) (hn1 : 0 < n1)
    (hlt : n1 < n2) (hq : q ≠ 0) :
    m / (mu0 * n2 * q ^ 2) < m / (mu0 * n1 * q ^ 2) := by
  have h1 : mu0 * n1 < mu0 * n2 := mul_lt_mul_of_pos_left hlt hmu
  have h2 : mu0 * n1 * q ^ 2 < mu0 * n2 * q ^ 2 :=
    mul_lt_mul_of_pos_right h1 (sq_pos_of_ne_zero hq)
  exact div_lt_div_of_pos_left hm (mul_pos (mul_pos hmu hn1) (sq_pos_of_ne_zero hq)) h2

/-- Ginzburg-Landau ratio lam / xi exceeds 1 iff coherence length xi < penetration depth lam. -/
theorem ginzburg_landau_gt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam xi : K) (hxi : 0 < xi) :
    1 < lam / xi ↔ xi < lam :=
  one_lt_div hxi

/-- Josephson coupling energy Ej * (1 - c) lies in [0, 2 * Ej] for Ej >= 0 and c in [-1, 1]. -/
theorem josephson_energy_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ej c : K) (hE : 0 ≤ Ej) (hc : |c| ≤ 1) :
    0 ≤ Ej * (1 - c) ∧ Ej * (1 - c) ≤ 2 * Ej := by
  have hc2 := abs_le.mp hc
  exact ⟨mul_nonneg hE (by linarith), by nlinarith⟩

/-- Abrikosov quantized magnetic flux n * (h / (2 * e)) is additive in vortex number n. -/
theorem abrikosov_flux_add {K : Type*} [Field K] (n1 n2 h e : K) :
    (n1 + n2) * (h / (2 * e)) = n1 * (h / (2 * e)) + n2 * (h / (2 * e)) := by
  ring

/-- Hall voltage I * B / (n * e * t) grows strictly with magnetic field B. -/
theorem hall_voltage_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (I B1 B2 n e t : K) (hI : 0 < I) (hB : B1 < B2) (hn : 0 < n) (he : 0 < e) (ht : 0 < t) :
    I * B1 / (n * e * t) < I * B2 / (n * e * t) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hB hI) (mul_pos (mul_pos hn he) ht)

end J0LondonDepthGinzburgLandauJosephsonAbrikosovHallVoltage
