import Mathlib.Tactic

/-!
# Prandtl Number, Nusselt Number, Mach Stagnation, Drag Force, and Elasticity

Five transport-phenomena, aerodynamics, and microeconomics-elasticity theorems:
1. Prandtl number dimensionless identity Pr = nu / alpha = mu * cp / k.
2. Nusselt number enhancement ratio Nu = h * L / k >= 1.
3. Isentropic Mach stagnation temperature ratio T0 / T > 1.
4. Quadratic drag force quadruples on doubling speed and is even in velocity.
5. Linear demand midpoint achieves exact unit price elasticity |e| = 1.
-/

namespace J0PrandtlNusseltMachDragElasticity

/-- Prandtl number identity relating momentum diffusivity and thermal diffusivity. -/
theorem prandtl_number_identity {K : Type*} [Field K]
    (mu rho cp k : K) (hrho : rho ≠ 0) (hk : k ≠ 0) (hcp : cp ≠ 0) :
    (mu / rho) / (k / (rho * cp)) = mu * cp / k := by
  field_simp [hrho, hk, hcp]

/-- Nusselt number Nu = h*L/k >= 1 under convection dominance k <= h*L. -/
theorem nusselt_number_ge_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h L k : K) (hk : 0 < k) (hconv : k ≤ h * L) :
    1 ≤ h * L / k ∧ h * L / k - 1 = (h * L - k) / k := by
  exact ⟨(one_le_div hk).mpr hconv, by field_simp [hk.ne']⟩

/-- Mach stagnation temperature ratio strictly exceeds 1 for gamma > 1 and M > 0. -/
theorem mach_stagnation_ratio {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gam M : K) (hg : 1 < gam) (hM : 0 < M) :
    1 < 1 + (gam - 1) / 2 * M ^ 2 := by
  have h1 : 0 < (gam - 1) / 2 := by linarith
  have h2 : 0 < M ^ 2 := sq_pos_of_pos hM
  nlinarith

/-- Quadratic aerodynamic drag quadruples when velocity doubles and is even. -/
theorem drag_quadratic_law {K : Type*} [Field K] [CharZero K] (Cd rho A v : K) :
    let F (vel : K) := Cd * rho * A * vel ^ 2 / 2
    F (2 * v) = 4 * F v ∧ F (-v) = F v := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Linear demand Q = a - b*P reaches unit elasticity at midpoint P = a / (2*b). -/
theorem demand_midpoint_unit_elasticity {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let P := a / (2 * b)
    let Q := a - b * P
    b * P / Q = 1 ∧ Q = a / 2 := by
  dsimp only
  have hQ : a - b * (a / (2 * b)) = a / 2 := by field_simp [hb]; ring
  rw [hQ]
  exact ⟨by field_simp [ha, hb], rfl⟩

end J0PrandtlNusseltMachDragElasticity
