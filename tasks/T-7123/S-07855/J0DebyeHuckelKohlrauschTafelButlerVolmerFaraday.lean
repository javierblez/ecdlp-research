import Mathlib.Tactic

/-!
# Debye-Huckel, Kohlrausch, Tafel Equation, Butler-Volmer, and Faraday Electrolysis

Five electrochemistry and electrolyte-solution theorems:
1. Debye-Huckel ionic strength (1/2) * sum c_i * z_i^2 is nonnegative when c_i >= 0.
2. Kohlrausch dilution law Lam0 - K * r strictly decreases as root concentration r increases.
3. Tafel overpotential a + b * l grows strictly with log-current density l for b > 0.
4. Butler-Volmer exchange-current identity i0 * (1 - 1) = 0 at equilibrium.
5. Faraday electrolysis deposited mass M * I * t / (n * F) is strictly linear in charge I * t.
-/

namespace J0DebyeHuckelKohlrauschTafelButlerVolmerFaraday

/-- Debye-Huckel ionic strength (1/2) * sum c_i * z_i^2 >= 0 for concentrations c_i >= 0. -/
theorem debye_huckel_nonneg {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (c z : ι → K) (hc : ∀ i ∈ s, 0 ≤ c i) :
    0 ≤ (∑ i ∈ s, c i * z i ^ 2) / 2 :=
  div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)) (by norm_num)

/-- Kohlrausch conductivity Lam0 - Kc * r strictly decreases with concentration factor r. -/
theorem kohlrausch_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L0 Kc r1 r2 : K) (hK : 0 < Kc) (hlt : r1 < r2) :
    L0 - Kc * r2 < L0 - Kc * r1 := by
  nlinarith

/-- Tafel overpotential a + b * l strictly increases with log-current l when slope b > 0. -/
theorem tafel_slope_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b l1 l2 : K) (hb : 0 < b) (hlt : l1 < l2) :
    a + b * l1 < a + b * l2 := by
  nlinarith

/-- Butler-Volmer net current i0 * (ea - ec) vanishes iff ea = ec (for exchange current i0 != 0). -/
theorem butler_volmer_eq_iff {K : Type*} [CommRing K] [IsDomain K]
    (i0 ea ec : K) (hi : i0 ≠ 0) :
    i0 * (ea - ec) = 0 ↔ ea = ec := by
  rw [mul_eq_zero, or_iff_right hi, sub_eq_zero]

/-- Faraday electrolysis mass M * Q / (n * F) is strictly linear in transferred charge Q. -/
theorem faraday_mass_linear {K : Type*} [Field K] (M Q1 Q2 n F a : K) :
    M * (Q1 + a * Q2) / (n * F) = M * Q1 / (n * F) + a * (M * Q2 / (n * F)) := by
  ring

end J0DebyeHuckelKohlrauschTafelButlerVolmerFaraday
