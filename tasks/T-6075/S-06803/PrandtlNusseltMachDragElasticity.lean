import Mathlib.Tactic

/-!
# Prandtl Number, Nusselt Number, Mach Number, Drag Coefficient, and Elasticity

Five fluid-dynamics, heat-transfer, aerodynamics, and microeconomics-elasticity theorems:
1. Prandtl number dimensionless identity Pr = nu / alpha = mu * c_p / k.
2. Nusselt number heat-flux enhancement ratio h*L/k >= 1 under convection.
3. Mach number stagnation temperature ratio T0/T = 1 + (gamma - 1)/2 * M^2 > 1.
4. Aerodynamic drag force quadratic velocity scaling: doubling speed quadruples drag.
5. Point price elasticity of demand e = - (P/Q) * s at linear demand midpoint hits 1.
-/

namespace PrandtlNusseltMachDragElasticity

/-- Prandtl number equivalence nu/alpha = mu*c_p/k when nu = mu/rho and alpha = k/(rho*c_p). -/
theorem prandtl_number_equiv {K : Type*} [Field K]
    (mu rho cp k : K) (hrho : rho ≠ 0) (hk : k ≠ 0) (hcp : cp ≠ 0) :
    (mu / rho) / (k / (rho * cp)) = mu * cp / k := by
  field_simp [hrho, hk, hcp]

/-- Nusselt number Nu = h*L/k >= 1 whenever convective conductance h*L >= k. -/
theorem nusselt_convection_ge_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h L k : K) (hk : 0 < k) (hconv : k ≤ h * L) :
    1 ≤ h * L / k ∧ h * L / k - 1 = (h * L - k) / k := by
  exact ⟨(one_le_div hk).mpr hconv, by field_simp [hk.ne']⟩

/-- Isentropic Mach stagnation temperature ratio T0/T > 1 for gamma > 1 and M > 0. -/
theorem mach_stagnation_temp_gt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gam M : K) (hg : 1 < gam) (hM : 0 < M) :
    1 < 1 + (gam - 1) / 2 * M ^ 2 := by
  have h1 : 0 < (gam - 1) / 2 := by linarith
  have h2 : 0 < M ^ 2 := sq_pos_of_pos hM
  nlinarith

/-- Quadratic drag law F_D = Cd * rho * A * v^2 / 2 quadruples when speed doubles. -/
theorem drag_force_quadratic_scaling {K : Type*} [Field K] [CharZero K]
    (Cd rho A v : K) :
    let F (vel : K) := Cd * rho * A * vel ^ 2 / 2
    F (2 * v) = 4 * F v ∧ F (-v) = F v := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Linear demand Q = a - b*P has unit elasticity |e| = 1 precisely at midpoint P = a / (2*b). -/
theorem linear_demand_unit_elasticity {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let P := a / (2 * b)
    let Q := a - b * P
    b * P / Q = 1 ∧ Q = a / 2 := by
  dsimp only
  have hQ : a - b * (a / (2 * b)) = a / 2 := by field_simp [hb]; ring
  rw [hQ]
  exact ⟨by field_simp [ha, hb], rfl⟩

end PrandtlNusseltMachDragElasticity
