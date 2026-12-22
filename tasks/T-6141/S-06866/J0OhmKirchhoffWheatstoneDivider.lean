import Mathlib.Tactic

/-!
# Ohm's Law, Kirchhoff Voltage/Current Laws, Wheatstone Bridge, and Voltage Divider

Five classical electrical-circuit theorems:
1. Ohm's law power dissipation identities P = V*I = I^2*R = V^2/R.
2. Kirchhoff's voltage law (KVL) loop telescoping around a 4-branch circuit.
3. Kirchhoff's current law (KCL) parallel conductance additivity.
4. Wheatstone bridge null-deflection balance condition R1*R4 = R2*R3.
5. Voltage divider ratio bounds and exact sum-to-input conservation.
-/

namespace J0OhmKirchhoffWheatstoneDivider

/-- Ohm's law V = I * R implies P = V*I = I^2*R = V^2/R. -/
theorem ohm_law_power_identities {K : Type*} [Field K] (V I R : K)
    (hR : R ≠ 0) (hohm : V = I * R) :
    V * I = I ^ 2 * R ∧ V * I = V ^ 2 / R := by
  rw [hohm]
  exact ⟨by ring, by field_simp [hR]⟩

/-- Kirchhoff's voltage law around a 4-node closed loop sums potential drops to zero. -/
theorem kirchhoff_voltage_loop {K : Type*} [CommRing K] (v0 v1 v2 v3 : K) :
    (v0 - v1) + (v1 - v2) + (v2 - v3) + (v3 - v0) = 0 := by
  ring

/-- Kirchhoff's current law for two parallel resistors gives exact equivalent resistance. -/
theorem kirchhoff_current_parallel {K : Type*} [Field K] (V R1 R2 : K)
    (h1 : R1 ≠ 0) (h2 : R2 ≠ 0) (hs : R1 + R2 ≠ 0) :
    V / R1 + V / R2 = V / ((R1 * R2) / (R1 + R2)) := by
  field_simp [h1, h2, hs]
  ring

/-- Wheatstone bridge is balanced (zero midpoint voltage) iff R1 * R4 = R2 * R3. -/
theorem wheatstone_bridge_balance {K : Type*} [Field K] (Vs R1 R2 R3 R4 : K)
    (hVs : Vs ≠ 0) (h12 : R1 + R2 ≠ 0) (h34 : R3 + R4 ≠ 0) :
    Vs * (R2 / (R1 + R2)) = Vs * (R4 / (R3 + R4)) ↔ R1 * R4 = R2 * R3 := by
  constructor
  · intro h
    have h2 : R2 / (R1 + R2) = R4 / (R3 + R4) := mul_left_cancel₀ hVs h
    rw [div_eq_div_iff h12 h34] at h2
    linear_combination -h2
  · intro h
    congr 1
    rw [div_eq_div_iff h12 h34]
    linear_combination -h

/-- Resistive voltage divider outputs sum to Vs and lie in [0, Vs] for nonnegative R1, R2. -/
theorem voltage_divider_conservation {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Vs R1 R2 : K) (hVs : 0 ≤ Vs) (h1 : 0 ≤ R1) (h2 : 0 ≤ R2)
    (hs : 0 < R1 + R2) :
    Vs * (R1 / (R1 + R2)) + Vs * (R2 / (R1 + R2)) = Vs ∧
    0 ≤ Vs * (R2 / (R1 + R2)) ∧ Vs * (R2 / (R1 + R2)) ≤ Vs := by
  refine ⟨by field_simp [hs.ne'], mul_nonneg hVs (div_nonneg h2 hs.le), ?_⟩
  have hle : R2 / (R1 + R2) ≤ 1 := (div_le_one hs).mpr (by linarith)
  nlinarith

end J0OhmKirchhoffWheatstoneDivider
