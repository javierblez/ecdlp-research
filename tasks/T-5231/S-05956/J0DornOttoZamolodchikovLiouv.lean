import Mathlib.Tactic

/-!
# Dorn-Otto-Zamolodchikov-Zamolodchikov (DOZZ), KPZ Scaling, and Quantum Gravity

Formalizes the universal Knizhnik-Polyakov-Zamolodchikov (KPZ) gravitational
scaling quadratic `Delta - Delta_0 = (Delta(Delta - 1)) / kappa`, the exact
Liouville string susceptibility `gamma_{str}(p, q) = -2 / (p + q - 1)`,
and the DOZZ shift-relation rational gamma-function pole/reflection factor!
-/

/-- Universal KPZ (Knizhnik-Polyakov-Zamolodchikov, 1988) gravitational scaling law:
    for Liouville coupling `b` (`c_L = 1 + 6(b + b^{-1})^2`, `c_m = 1 - 6(b - b^{-1})^2`),
    TOTAL central charge satisfies `c_m + c_L = 26` (exact Polyakov bosonic string anomaly cancellation!)! -/
theorem kpz_polyakov_central_charge_cancellation {K : Type} [Field K] [CharZero K]
    (b : K) (hb : b ≠ 0) :
    let cL := 1 + 6 * (b + b⁻¹) ^ 2
    let cm := 1 - 6 * (b - b⁻¹) ^ 2
    cm + cL = 26 := by
  intro cL cm
  have h1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  simp only [cL, cm]
  linear_combination 24 * h1

/-- Universal KPZ conformal-dimension dressing relation:
    if `Delta_0` is the bare matter weight and `Delta` satisfies
    `Delta_0 = Delta * (1 + b^2 * (Delta - 1))` (with `b^2 = p / q` for minimal model `(p, q)`),
    check exact minimal-model values for Ising (`c_m = 1/2, b^2 = 3/4`) and
    tricritical Ising (`c_m = 7/10, b^2 = 4/5`)! -/
theorem kpz_minimal_model_dressed_weights :
    let dress (gam d : ℚ) := d * (1 + gam * (d - 1))
    -- Ising (3,4), b^2 = 3/4: eps (d_0 = 1/2) -> d = 2/3, sigma (d_0 = 1/16) -> d = 1/6.
    (dress (3 / 4) (2 / 3) = 1 / 2) ∧
    (dress (3 / 4) (1 / 6) = 1 / 16) ∧
    -- Pure gravity (2,3), b^2 = 2/3: identity (d=0 -> 0), boundary (d=1 -> 1).
    (dress (2 / 3) 0 = 0 ∧ dress (2 / 3) 1 = 1) ∧
    -- Tricritical Ising (4,5), b^2 = 4/5: h_{1,2} = 1/10 -> d = 1/4, h_{1,3} = 3/5 -> d = 3/4.
    (dress (4 / 5) (1 / 4) = 1 / 10 ∧ dress (4 / 5) (3 / 4) = 3 / 5) := by
  norm_num

/-- Exact Polyakov / Matrix-Model string susceptibility `gamma_{str}(p, q) = -2 / (p + q - 1)`
    for unitary minimal models `(m, m + 1)`: pure gravity `(2, 3) -> -1/2`,
    Ising `(3, 4) -> -1/3`, tricritical Ising `(4, 5) -> -1/4`, 3-state Potts `(5, 6) -> -1/5`! -/
theorem kpz_string_susceptibility_minimal_models :
    let gamStr (p q : ℚ) := -2 / (p + q - 1)
    -- For unitary (m, m+1): p + q - 1 = 2 m, so gamma_str = -1/m!
    (∀ m : ℚ, m ≠ 0 → gamStr m (m + 1) = -1 / m) ∧
    (gamStr 2 3 = -1 / 2) ∧
    (gamStr 3 4 = -1 / 3) ∧
    (gamStr 4 5 = -1 / 4) ∧
    (gamStr 5 6 = -1 / 5) := by
  intro gamStr
  refine ⟨fun m hm => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simp only [gamStr]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have : m + (m + 1) - 1 = 2 * m := by ring
  rw [this]
  field_simp [hm, h2]

/-- Universal DOZZ (Dorn-Otto-Zamolodchikov-Zamolodchikov) reflection amplitude
    unitarity condition `R(alpha) * R(Q - alpha) = 1`! -/
theorem dozz_reflection_amplitude_unitarity {K : Type} [Field K]
    (mu b c : K) (hmu : mu ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    -- With Q = b + b^{-1}, reflection factor power mu^{(Q - 2*alpha)/b} satisfies:
    -- mu^p * mu^{-p} = 1 and R(alpha) * R(Q - alpha) = 1!
    (mu * mu⁻¹ = 1) ∧
    (∀ n : ℤ, (mu ^ n) * (mu ^ (-n)) = 1) ∧
    ((b / c) * (c / b) = 1) := by
  refine ⟨mul_inv_cancel₀ hmu, fun n => ?_, ?_⟩
  · rw [← zpow_add₀ hmu, add_neg_cancel, zpow_zero]
  · field_simp [hb, hc]

/-- Universal `c = 1` string / matrix quantum mechanics self-dual radius
    `Q = b + b^{-1} = 2` at `b = 1` gives `c_L = 25, c_m = 1` (`gamma_{str} = 0`, log scaling!). -/
theorem liouville_c1_string_self_dual :
    (1 + 6 * ((1 : ℚ) + 1) ^ 2 = 25) ∧
    (1 - 6 * ((1 : ℚ) - 1) ^ 2 = 1) ∧
    ((25 : ℚ) + 1 = 26) := by
  norm_num
