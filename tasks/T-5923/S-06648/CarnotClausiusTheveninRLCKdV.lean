import Mathlib.Tactic

/-!
# Carnot-Clausius, Thevenin-Norton, RLC Resonance, Smith Chart, and KdV/Burgers

Five thermodynamics, circuit-theory, microwave-engineering, and integrable-PDE theorems:
1. Carnot efficiency ceiling and Clausius inequality eta <= 1 - Tc / Th.
2. Thevenin-Norton equivalence: exact linear V-I curve invariance under transformation.
3. RLC series resonance frequency omega_0^2 = 1 / (L*C) cancels reactive impedance.
4. Smith chart reflection coefficient Gamma = (z - 1) / (z + 1) stays inside unit disk for Re(z) > 0.
5. Burgers/KdV conserved mass flux telescoping identity over periodic discrete grid.
-/

namespace CarnotClausiusTheveninRLCKdV

/-- Clausius inequality Q_c/T_c >= Q_h/T_h yields the Carnot efficiency bound eta <= 1 - T_c/T_h. -/
theorem carnot_clausius_efficiency_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Qh Qc Th Tc : K)
    (hQh : 0 < Qh) (hTh : 0 < Th) (hTc : 0 < Tc)
    (hclausius : Qh / Th ≤ Qc / Tc) :
    (Qh - Qc) / Qh ≤ 1 - Tc / Th := by
  have hQc : Qc ≥ Qh * Tc / Th := by
    have hmul := mul_le_mul_of_nonneg_right hclausius hTc.le
    rw [div_mul_cancel₀ _ hTc.ne'] at hmul
    linarith [show Qh / Th * Tc = Qh * Tc / Th by ring]
  rw [show (Qh - Qc) / Qh = 1 - Qc / Qh by field_simp [hQh.ne']]
  have : Tc / Th ≤ Qc / Qh := by
    rw [div_le_div_iff₀ hTh hQh]
    have h := (div_le_iff₀ hTh).mp hQc
    linarith
  linarith

/-- Thevenin (Vth, R) and Norton (In = Vth/R, R) equivalents produce identical load currents. -/
theorem thevenin_norton_equivalence {K : Type*} [Field K]
    (Vth R RL : K) (hR : R ≠ 0) (hsum : R + RL ≠ 0) :
    let In := Vth / R
    let iThev := Vth / (R + RL)
    let iNort := In * (R / (R + RL))
    iThev = iNort ∧ Vth - R * iThev = RL * iThev := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [hR, hsum]
  · field_simp [hsum]
    ring

/-- At RLC resonance w^2 * L * C = 1, inductive and capacitive reactances cancel exactly. -/
theorem rlc_series_resonance {K : Type*} [Field K]
    (w L C R : K) (hw : w ≠ 0) (hC : C ≠ 0) (hres : w ^ 2 * L * C = 1) :
    let XL := w * L
    let XC := 1 / (w * C)
    XL - XC = 0 ∧ R ^ 2 + (XL - XC) ^ 2 = R ^ 2 := by
  dsimp only
  have hzero : w * L - 1 / (w * C) = 0 := by
    field_simp [hw, hC]
    linear_combination hres
  exact ⟨hzero, by rw [hzero]; ring⟩

/-- Smith chart bilinear map Gamma = (z - 1)/(z + 1) maps right half-plane into unit disk. -/
theorem smith_chart_unit_disk_map {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r x : K) (hr : 0 < r) :
    ((r - 1) ^ 2 + x ^ 2) / ((r + 1) ^ 2 + x ^ 2) < 1 := by
  have hden : 0 < (r + 1) ^ 2 + x ^ 2 := by positivity
  rw [div_lt_one hden]
  nlinarith

/-- Discrete periodic Burgers/KdV conservation law: total mass is preserved by flux differences. -/
theorem burgers_kdv_discrete_mass_conservation {K : Type*} [Field K] (u f : Fin 4 → K)
    (hstep : ∀ i : Fin 4, u i = f i - f (i + 1)) :
    u 0 + u 1 + u 2 + u 3 = 0 := by
  rw [hstep 0, hstep 1, hstep 2, hstep 3]
  have h01 : (0 : Fin 4) + 1 = 1 := by decide
  have h11 : (1 : Fin 4) + 1 = 2 := by decide
  have h21 : (2 : Fin 4) + 1 = 3 := by decide
  have h31 : (3 : Fin 4) + 1 = 0 := by decide
  rw [h01, h11, h21, h31]
  ring

end CarnotClausiusTheveninRLCKdV
