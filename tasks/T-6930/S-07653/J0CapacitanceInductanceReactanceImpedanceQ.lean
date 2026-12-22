import Mathlib.Tactic

/-!
# Capacitance, Inductance, Reactance, Impedance, and Quality Factor

Five AC-circuit and resonance theorems:
1. Series-parallel capacitance duality: C_series = C1 * C2 / (C1 + C2) <= min C1 C2 < C1 + C2.
2. Inductance stored magnetic energy (1/2) * L * I^2 is nonnegative and quadratic in current I.
3. Inductive reactance X_L = omega * L grows strictly with angular frequency omega.
4. Series RLC impedance magnitude squared R^2 + (X_L - X_C)^2 >= R^2 with equality at resonance.
5. Quality factor Q = omega * L / R is positive and increases as resistance R decreases.
-/

namespace J0CapacitanceInductanceReactanceImpedanceQ

/-- Two positive capacitors satisfy C_series = C1*C2/(C1+C2) <= min C1 C2 < C1 + C2 = C_parallel. -/
theorem capacitance_series_lt_parallel {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c1 c2 : K) (h1 : 0 < c1) (h2 : 0 < c2) :
    let cs := (c1 * c2) / (c1 + c2)
    0 < cs ∧ cs ≤ min c1 c2 ∧ cs < c1 + c2 := by
  dsimp only
  have hd : 0 < c1 + c2 := by linarith
  have hle1 : (c1 * c2) / (c1 + c2) ≤ c1 := (div_le_iff₀ hd).mpr (by nlinarith)
  have hle2 : (c1 * c2) / (c1 + c2) ≤ c2 := (div_le_iff₀ hd).mpr (by nlinarith)
  exact ⟨div_pos (mul_pos h1 h2) hd, le_min hle1 hle2, by linarith⟩

/-- Inductor stored energy L * I^2 / 2 is nonnegative and scales by 4 when current doubles. -/
theorem inductance_energy_quad {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L I : K) (hL : 0 ≤ L) :
    0 ≤ L * I ^ 2 / 2 ∧ L * (2 * I) ^ 2 / 2 = 4 * (L * I ^ 2 / 2) :=
  ⟨div_nonneg (mul_nonneg hL (sq_nonneg I)) (by norm_num), by ring⟩

/-- Inductive reactance w * L increases strictly with frequency w for positive L > 0. -/
theorem reactance_freq_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 L : K) (hlt : w1 < w2) (hL : 0 < L) :
    w1 * L < w2 * L :=
  mul_lt_mul_of_pos_right hlt hL

/-- Series RLC impedance squared R^2 + (xl - xc)^2 >= R^2 with minimum uniquely at resonance. -/
theorem impedance_resonance_min {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (R xl xc : K) :
    R ^ 2 ≤ R ^ 2 + (xl - xc) ^ 2 ∧
      (R ^ 2 + (xl - xc) ^ 2 = R ^ 2 ↔ xl = xc) :=
  ⟨by nlinarith [sq_nonneg (xl - xc)],
    ⟨fun h => sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h => by simp [h]⟩⟩

/-- RLC quality factor wL / R is positive and strictly decreases as damping resistance R increases. -/
theorem quality_factor_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (wL r1 r2 : K) (hw : 0 < wL) (hr1 : 0 < r1) (hlt : r1 < r2) :
    0 < wL / r1 ∧ wL / r2 < wL / r1 :=
  ⟨div_pos hw hr1, div_lt_div_of_pos_left hw hr1 hlt⟩

end J0CapacitanceInductanceReactanceImpedanceQ
