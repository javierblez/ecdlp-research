import Mathlib.Tactic

/-!
# Pascal Law, Buoyancy, Kutta-Joukowski Lift, Beam Deflection, and Hooke Stress

Five fluid-statics, aerodynamics, and structural-mechanics theorems:
1. Pascal hydrostatic pressure p0 + rho * g * h grows strictly with depth h.
2. Archimedes buoyancy force rho * g * V equals displaced fluid weight and is linear in V.
3. Kutta-Joukowski lift L = rho * U * Gamma reverses sign when circulation reverses.
4. Cantilever tip deflection F * L^3 / (3 * E * I) scales strictly with load F.
5. Hooke uniaxial strain-energy density (1/2) * E * eps^2 is nonnegative and zero iff eps = 0.
-/

namespace J0PascalBuoyancyKuttaBeamHooke

/-- Pascal hydrostatic pressure increases strictly with depth when rho > 0 and g > 0. -/
theorem pascal_pressure_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p0 rho g h1 h2 : K) (hrho : 0 < rho) (hg : 0 < g) (hlt : h1 < h2) :
    p0 + rho * g * h1 < p0 + rho * g * h2 := by
  have := mul_lt_mul_of_pos_left hlt (mul_pos hrho hg)
  linarith

/-- Archimedes buoyancy force rho * g * V is additive in displaced volume V. -/
theorem buoyancy_additive {K : Type*} [CommRing K] (rho g V1 V2 : K) :
    rho * g * (V1 + V2) = rho * g * V1 + rho * g * V2 := by
  ring

/-- Kutta-Joukowski lift rho * U * Gamma is antisymmetric in circulation and vanishes at Gamma = 0. -/
theorem kutta_joukowski_props {K : Type*} [CommRing K] (rho U gam : K) :
    rho * U * (-gam) = -(rho * U * gam) ∧ rho * U * 0 = 0 :=
  ⟨by ring, by ring⟩

/-- Cantilever beam tip deflection F * L^3 / (3 * E * I) grows strictly with applied force F. -/
theorem beam_deflection_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F1 F2 L E I : K) (hF : F1 < F2) (hL : 0 < L) (hE : 0 < E) (hI : 0 < I) :
    F1 * L ^ 3 / (3 * E * I) < F2 * L ^ 3 / (3 * E * I) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hF (pow_pos hL 3)) (by positivity)

/-- Hooke elastic strain energy density E * eps^2 / 2 is nonnegative and zero iff eps = 0. -/
theorem hooke_strain_energy_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E eps : K) (hE : 0 < E) :
    0 ≤ E * eps ^ 2 / 2 ∧ (E * eps ^ 2 / 2 = 0 ↔ eps = 0) := by
  refine ⟨div_nonneg (mul_nonneg hE.le (sq_nonneg eps)) (by norm_num), ?_⟩
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : K) ≠ 0), mul_eq_zero,
    or_iff_right hE.ne', sq_eq_zero_iff]

end J0PascalBuoyancyKuttaBeamHooke
