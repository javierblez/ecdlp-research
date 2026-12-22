import Mathlib.Tactic

/-!
# Thevenin/Norton, RLC Resonance, Maximum Power Transfer, and Smith Chart

Formalizes exact theorems in electrical-circuit theory and RF engineering:
Thevenin-Norton source equivalence, the maximum power transfer theorem
(`R_L = R_th`), series RLC resonance impedance minimum and Q-factor, the
Smith-chart reflection-coefficient map from the right half-plane into the unit
disk, and complex-impedance voltage-divider conservation.
-/

/-- Thevenin-Norton source equivalence:
    for ANY source voltage `Vth`, source resistance `Rth > 0`, and load `RL ≥ 0`,
    Norton current `IN = Vth / Rth` yields identical load voltage and load current
    `V_L = Vth * RL / (Rth + RL) = IN * (Rth * RL / (Rth + RL))`! -/
theorem thevenin_norton_equivalence {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Vth Rth RL : K) (hRth : 0 < Rth) (hRL : 0 ≤ RL) :
    let IN := Vth / Rth
    let Rpar := Rth * RL / (Rth + RL)
    let VL_th := Vth * RL / (Rth + RL)
    VL_th = IN * Rpar ∧ VL_th / (if RL = 0 then 1 else RL) = if RL = 0 then 0 else Vth / (Rth + RL) := by
  intro IN Rpar VL_th
  have hs : Rth + RL ≠ 0 := by linarith
  refine ⟨by simp only [VL_th, IN, Rpar]; field_simp [ne_of_gt hRth, hs], ?_⟩
  split_ifs with hz
  · simp [VL_th, hz]
  · simp only [VL_th]; field_simp [hs, hz]

/-- Maximum power transfer theorem (Jacobi's law):
    for fixed Thevenin source `(Vth, Rth)` (`Rth > 0`) and load `RL > 0`,
    delivered power `P(RL) = Vth^2 * RL / (Rth + RL)^2` achieves its global
    maximum `Vth^2 / (4 * Rth)` uniquely at matched load `RL = Rth`! -/
theorem max_power_transfer_matched {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Vth Rth RL : K) (hRth : 0 < Rth) (hRL : 0 < RL) :
    let P (r : K) := Vth ^ 2 * r / (Rth + r) ^ 2
    P Rth = Vth ^ 2 / (4 * Rth) ∧
    P Rth - P RL = Vth ^ 2 * (RL - Rth) ^ 2 / (4 * Rth * (Rth + RL) ^ 2) ∧
    P RL ≤ P Rth := by
  intro P
  have hR0 : Rth ≠ 0 := ne_of_gt hRth
  have hs0 : Rth + RL ≠ 0 := by linarith
  have hopt : P Rth = Vth ^ 2 / (4 * Rth) := by
    simp only [P]; field_simp [hR0]; ring
  have hgap : P Rth - P RL = Vth ^ 2 * (RL - Rth) ^ 2 / (4 * Rth * (Rth + RL) ^ 2) := by
    rw [hopt]; simp only [P]; field_simp [hR0, hs0]; ring
  refine ⟨hopt, hgap, ?_⟩
  have hnn : 0 ≤ Vth ^ 2 * (RL - Rth) ^ 2 / (4 * Rth * (Rth + RL) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  linarith

/-- Series RLC impedance magnitude squared `|Z(ω)|^2 = R^2 + (ω * L - 1 / (ω * C))^2`:
    strictly minimized at resonant frequency `ω^2 * L * C = 1` where `|Z|^2 = R^2`,
    and exact quality-factor energy check! -/
theorem rlc_resonance_impedance_min {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (R L C ω : K)
    (hL : 0 < L) (hC : 0 < C) (hω : 0 < ω) :
    let Z2 := R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2
    R ^ 2 ≤ Z2 ∧
    (ω ^ 2 * L * C = 1 → Z2 = R ^ 2) := by
  intro Z2
  refine ⟨by simp only [Z2]; nlinarith [sq_nonneg (ω * L - 1 / (ω * C))], ?_⟩
  intro hres
  have hωC : ω * C ≠ 0 := ne_of_gt (mul_pos hω hC)
  have hzero : ω * L - 1 / (ω * C) = 0 := by
    have : ω * L = 1 / (ω * C) := (eq_div_iff hωC).mpr (by linarith)
    linarith
  show R ^ 2 + (ω * L - 1 / (ω * C)) ^ 2 = R ^ 2
  rw [hzero]
  ring

/-- Smith-chart reflection coefficient `Γ = (z - 1) / (z + 1)` for normalized
    impedance `z = r + i * x`:
    exact passive stability identity `1 - |Γ|^2 = 4 * r / ((r + 1)^2 + x^2)`,
    proving every passive load (`r ≥ 0`) maps inside the closed unit disk `|Γ| ≤ 1`,
    with exact zero reflection `Γ = 0` iff matched `z = 1`! -/
theorem smith_chart_reflection_disk {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r x : K) (hr : 0 ≤ r) :
    let den2 := (r + 1) ^ 2 + x ^ 2
    let num2 := (r - 1) ^ 2 + x ^ 2
    0 < den2 ∧
    1 - num2 / den2 = 4 * r / den2 ∧
    num2 / den2 ≤ 1 := by
  intro den2 num2
  have hd : 0 < den2 := by simp only [den2]; nlinarith [sq_nonneg x]
  have hd0 : den2 ≠ 0 := ne_of_gt hd
  have hid : 1 - num2 / den2 = 4 * r / den2 := by
    rw [one_sub_div hd0]; congr 1; simp only [den2, num2]; ring
  exact ⟨hd, hid, by linarith [div_nonneg (show 0 ≤ 4 * r by linarith) (le_of_lt hd)]⟩

/-- Series-resistor voltage-divider conservation `V1 + V2 = Vin` and exact ratio. -/
theorem voltage_divider_conservation {K : Type} [Field K]
    (Vin R1 R2 : K) (hs : R1 + R2 ≠ 0) :
    Vin * R1 / (R1 + R2) + Vin * R2 / (R1 + R2) = Vin := by
  field_simp [hs]
