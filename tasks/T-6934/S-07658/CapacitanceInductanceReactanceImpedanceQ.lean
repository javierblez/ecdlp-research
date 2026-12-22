import Mathlib.Tactic

/-!
# Capacitance, Inductance, Reactance, Impedance, and Quality Factor

Five AC-circuit and resonance theorems:
1. Series capacitance <= min < parallel capacitance.
2. Inductor stored energy nonnegativity and 4x current doubling.
3. Inductive reactance frequency monotonicity.
4. Series RLC impedance minimized uniquely at resonance.
5. Quality factor decreases with resistance.
-/

namespace CapacitanceInductanceReactanceImpedanceQ

theorem cap_series_parallel {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c1 c2 : K) (h1 : 0 < c1) (h2 : 0 < c2) :
    0 < (c1 * c2) / (c1 + c2) ∧ (c1 * c2) / (c1 + c2) ≤ min c1 c2 ∧
      (c1 * c2) / (c1 + c2) < c1 + c2 := by
  have hd : 0 < c1 + c2 := by linarith
  have hle1 : (c1 * c2) / (c1 + c2) ≤ c1 := (div_le_iff₀ hd).mpr (by nlinarith)
  have hle2 : (c1 * c2) / (c1 + c2) ≤ c2 := (div_le_iff₀ hd).mpr (by nlinarith)
  exact ⟨div_pos (mul_pos h1 h2) hd, le_min hle1 hle2, by linarith⟩

theorem inductor_energy {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L I : K) (hL : 0 ≤ L) :
    0 ≤ L * I ^ 2 / 2 ∧ L * (2 * I) ^ 2 / 2 = 4 * (L * I ^ 2 / 2) :=
  ⟨div_nonneg (mul_nonneg hL (sq_nonneg I)) (by norm_num), by ring⟩

theorem reactance_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 L : K) (hlt : w1 < w2) (hL : 0 < L) : w1 * L < w2 * L :=
  mul_lt_mul_of_pos_right hlt hL

theorem impedance_res_min {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (R xl xc : K) :
    R ^ 2 ≤ R ^ 2 + (xl - xc) ^ 2 ∧ (R ^ 2 + (xl - xc) ^ 2 = R ^ 2 ↔ xl = xc) :=
  ⟨by nlinarith [sq_nonneg (xl - xc)],
    ⟨fun h => sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h => by simp [h]⟩⟩

theorem q_factor_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (wL r1 r2 : K) (hw : 0 < wL) (hr1 : 0 < r1) (hlt : r1 < r2) :
    0 < wL / r1 ∧ wL / r2 < wL / r1 :=
  ⟨div_pos hw hr1, div_lt_div_of_pos_left hw hr1 hlt⟩

end CapacitanceInductanceReactanceImpedanceQ
