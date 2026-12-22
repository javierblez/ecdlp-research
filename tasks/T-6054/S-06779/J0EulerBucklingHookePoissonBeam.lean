import Mathlib.Tactic

/-!
# Euler Buckling, Hooke's Law, Young's Modulus, Poisson Ratio, and Beam Bending

Five solid-mechanics and structural-engineering theorems:
1. Euler column buckling load quarters whenever effective length doubles.
2. Hooke's law quadratic strain energy increment equals trapezoidal work.
3. Young's modulus uniaxial stress-strain linearity and energy density E*eps^2/2.
4. Poisson ratio thermodynamic stability guarantees positive shear and bulk moduli.
5. Simply supported beam bending moment peaks uniquely at midspan with value w*L^2/8.
-/

namespace J0EulerBucklingHookePoissonBeam

/-- Euler critical buckling load drops by factor 4 when effective column length doubles. -/
theorem euler_buckling_quarter_law {K : Type*} [Field K] [CharZero K]
    (pi2 E I L : K) (hL : L ≠ 0) :
    pi2 * E * I / (2 * L) ^ 2 = (pi2 * E * I / L ^ 2) / 4 := by
  field_simp [hL]
  ring

/-- Hooke's law strain energy change equals average force times displacement. -/
theorem hooke_strain_work_identity {K : Type*} [Field K] [CharZero K] (k x1 x2 : K) :
    k * x2 ^ 2 / 2 - k * x1 ^ 2 / 2 = (k * x1 + k * x2) / 2 * (x2 - x1) := by
  ring

/-- Young's modulus energy density u = sigma^2 / (2*E) = E * eps^2 / 2 when sigma = E * eps. -/
theorem young_modulus_energy_density {K : Type*} [Field K] [CharZero K]
    (E eps sig : K) (hE : E ≠ 0) (hhooke : sig = E * eps) :
    sig ^ 2 / (2 * E) = E * eps ^ 2 / 2 := by
  rw [hhooke]
  field_simp [hE]

/-- Isotropic elasticity requires -1 < nu < 1/2 for positive shear and bulk moduli. -/
theorem poisson_ratio_moduli_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E nu : K) (hE : 0 < E) (hlo : -1 < nu) (hhi : nu < 1 / 2) :
    0 < E / (2 * (1 + nu)) ∧ 0 < E / (3 * (1 - 2 * nu)) := by
  exact ⟨div_pos hE (by linarith), div_pos hE (by linarith)⟩

/-- Uniformly loaded simply supported beam bending moment attains max w*L^2/8 at midspan. -/
theorem beam_bending_midspan_peak {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w L x : K) (hw : 0 ≤ w) :
    w * (L / 2) * (L - L / 2) / 2 = w * L ^ 2 / 8 ∧
    w * (L / 2) * (L - L / 2) / 2 - w * x * (L - x) / 2 = w * (x - L / 2) ^ 2 / 2 ∧
    w * x * (L - x) / 2 ≤ w * (L / 2) * (L - L / 2) / 2 := by
  have hd : w * (L / 2) * (L - L / 2) / 2 - w * x * (L - x) / 2 =
      w * (x - L / 2) ^ 2 / 2 := by ring
  refine ⟨by ring, hd, ?_⟩
  have hnn : 0 ≤ w * (x - L / 2) ^ 2 / 2 := by positivity
  linarith

end J0EulerBucklingHookePoissonBeam
