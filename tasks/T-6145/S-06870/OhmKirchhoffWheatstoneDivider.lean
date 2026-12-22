import Mathlib.Tactic

/-!
# Ohm's Law, Kirchhoff Voltage/Current, Wheatstone Bridge, and Voltage Divider

Five classical circuit-theory theorems:
1. Ohm's law power dissipation P = V*I = I^2*R = V^2/R.
2. Kirchhoff voltage law telescoping around a 4-node loop.
3. Kirchhoff current law parallel conductance equivalence.
4. Wheatstone bridge null-deflection balance condition R1*R4 = R2*R3.
5. Voltage divider output bounds and conservation.
-/

namespace OhmKirchhoffWheatstoneDivider

/-- Ohm's law V = I*R gives P = I^2*R = V^2/R. -/
theorem ohm_power_identities {K : Type*} [Field K] (V I R : K) (hR : R ≠ 0) (h : V = I * R) :
    V * I = I ^ 2 * R ∧ V * I = V ^ 2 / R := by
  rw [h]; exact ⟨by ring, by field_simp [hR]⟩

/-- Kirchhoff voltage law around a 4-node closed loop sums to zero. -/
theorem kvl_four_node_loop {K : Type*} [CommRing K] (v0 v1 v2 v3 : K) :
    (v0 - v1) + (v1 - v2) + (v2 - v3) + (v3 - v0) = 0 := by
  ring

/-- Kirchhoff current law parallel resistor equivalent resistance. -/
theorem kcl_parallel_equiv {K : Type*} [Field K] (V R1 R2 : K)
    (h1 : R1 ≠ 0) (h2 : R2 ≠ 0) (hs : R1 + R2 ≠ 0) :
    V / R1 + V / R2 = V / ((R1 * R2) / (R1 + R2)) := by
  field_simp [h1, h2, hs]
  ring

/-- Wheatstone bridge balance condition R1 * R4 = R2 * R3. -/
theorem wheatstone_balance_iff {K : Type*} [Field K] (Vs R1 R2 R3 R4 : K)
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

/-- Voltage divider sums to Vs and stays within [0, Vs]. -/
theorem voltage_divider_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Vs R1 R2 : K) (hVs : 0 ≤ Vs) (h1 : 0 ≤ R1) (h2 : 0 ≤ R2) (hs : 0 < R1 + R2) :
    Vs * (R1 / (R1 + R2)) + Vs * (R2 / (R1 + R2)) = Vs ∧
    0 ≤ Vs * (R2 / (R1 + R2)) ∧ Vs * (R2 / (R1 + R2)) ≤ Vs := by
  refine ⟨by field_simp [hs.ne'], mul_nonneg hVs (div_nonneg h2 hs.le), ?_⟩
  have hle : R2 / (R1 + R2) ≤ 1 := (div_le_one hs).mpr (by linarith)
  nlinarith

end OhmKirchhoffWheatstoneDivider
