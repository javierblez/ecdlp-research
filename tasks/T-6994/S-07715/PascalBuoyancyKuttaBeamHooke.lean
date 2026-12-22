import Mathlib.Tactic

/-!
# Pascal Law, Buoyancy, Kutta-Joukowski Lift, Beam Deflection, and Hooke Stress

Five fluid-statics, aerodynamics, and structural-mechanics theorems:
1. Pascal hydrostatic pressure monotonicity.
2. Archimedes buoyancy additivity.
3. Kutta-Joukowski lift antisymmetry and zero at zero circulation.
4. Cantilever beam deflection force monotonicity.
5. Hooke strain energy density zero iff zero strain.
-/

namespace PascalBuoyancyKuttaBeamHooke

theorem pascal_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p0 rho g h1 h2 : K) (hrho : 0 < rho) (hg : 0 < g) (hlt : h1 < h2) :
    p0 + rho * g * h1 < p0 + rho * g * h2 := by
  linarith [mul_lt_mul_of_pos_left hlt (mul_pos hrho hg)]

theorem buoyancy_add {K : Type*} [CommRing K] (rho g V1 V2 : K) :
    rho * g * (V1 + V2) = rho * g * V1 + rho * g * V2 := by
  ring

theorem kutta_antisymm {K : Type*} [CommRing K] (rho U gam : K) :
    rho * U * (-gam) = -(rho * U * gam) ∧ rho * U * 0 = 0 :=
  ⟨by ring, by ring⟩

theorem beam_defl_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F1 F2 L E I : K) (hF : F1 < F2) (hL : 0 < L) (hE : 0 < E) (hI : 0 < I) :
    F1 * L ^ 3 / (3 * E * I) < F2 * L ^ 3 / (3 * E * I) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hF (pow_pos hL 3)) (by positivity)

theorem hooke_energy_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E eps : K) (hE : 0 < E) :
    0 ≤ E * eps ^ 2 / 2 ∧ (E * eps ^ 2 / 2 = 0 ↔ eps = 0) := by
  refine ⟨div_nonneg (mul_nonneg hE.le (sq_nonneg eps)) (by norm_num), ?_⟩
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : K) ≠ 0), mul_eq_zero,
    or_iff_right hE.ne', sq_eq_zero_iff]

end PascalBuoyancyKuttaBeamHooke
