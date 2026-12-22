import Mathlib.Tactic

/-!
# Euler Buckling, Hooke's Law, Poisson Ratio, Beam Bending, and Mach Cone

Five continuum-mechanics, structural-engineering, and aerodynamics theorems:
1. Euler column buckling critical load ratio when effective length doubles (drops by 4x).
2. Hooke's law linear elasticity strain energy U = k*x^2/2 and work equivalence.
3. Poisson ratio isotropic bulk/shear moduli thermodynamic stability -1 < nu < 1/2.
4. Simply supported beam bending moment M(x) = w*x*(L-x)/2 maximized at midspan x = L/2.
5. Mach cone relation sin^2(mu) = 1/M^2 implies tan^2(mu) = 1/(M^2 - 1).
-/

namespace EulerBucklingHookePoissonBeamMach

/-- Euler buckling load P_cr = pi^2*E*I / (K*L)^2 drops by factor 4 when effective length doubles. -/
theorem euler_buckling_length_scaling {K : Type*} [Field K] [CharZero K]
    (pi2 E I L : K) (hL : L ≠ 0) :
    pi2 * E * I / (2 * L) ^ 2 = (pi2 * E * I / L ^ 2) / 4 := by
  field_simp [hL]
  ring

/-- Hooke's law spring energy U(x) = k*x^2/2 satisfies exact work-energy increment identity. -/
theorem hooke_law_strain_energy {K : Type*} [Field K] [CharZero K]
    (k x1 x2 : K) :
    k * x2 ^ 2 / 2 - k * x1 ^ 2 / 2 = (k * x1 + k * x2) / 2 * (x2 - x1) := by
  ring

/-- Isotropic elasticity stability: -1 < nu < 1/2 guarantees positive shear and bulk moduli. -/
theorem poisson_ratio_stability {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E nu : K) (hE : 0 < E) (hlo : -1 < nu) (hhi : nu < 1 / 2) :
    0 < E / (2 * (1 + nu)) ∧ 0 < E / (3 * (1 - 2 * nu)) := by
  constructor
  · exact div_pos hE (by linarith)
  · exact div_pos hE (by linarith)

/-- Simply supported uniformly loaded beam bending moment peaks at midspan L/2 with value w*L^2/8. -/
theorem beam_bending_midspan_max {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w L x : K) (hw : 0 ≤ w) :
    let M (t : K) := w * t * (L - t) / 2
    M (L / 2) = w * L ^ 2 / 8 ∧ M (L / 2) - M x = w * (x - L / 2) ^ 2 / 2 ∧ M x ≤ M (L / 2) := by
  dsimp only
  have hdiff : w * (L / 2) * (L - L / 2) / 2 - w * x * (L - x) / 2 =
      w * (x - L / 2) ^ 2 / 2 := by ring
  refine ⟨by ring, hdiff, ?_⟩
  have hnn : 0 ≤ w * (x - L / 2) ^ 2 / 2 := by positivity
  linarith

/-- Mach cone half-angle identity: s^2 = 1/M^2 and c^2 = 1 - s^2 imply s^2 / c^2 = 1/(M^2 - 1). -/
theorem mach_cone_angle_identity {K : Type*} [Field K]
    (M s c : K) (hM : M ≠ 0) (hM1 : M ^ 2 - 1 ≠ 0)
    (hs : s ^ 2 = 1 / M ^ 2) (hc : c ^ 2 = 1 - s ^ 2) :
    s ^ 2 / c ^ 2 = 1 / (M ^ 2 - 1) := by
  have hc_eq : c ^ 2 = (M ^ 2 - 1) / M ^ 2 := by rw [hc, hs]; field_simp [hM]
  rw [hs, hc_eq]
  field_simp [hM, hM1]

end EulerBucklingHookePoissonBeamMach
