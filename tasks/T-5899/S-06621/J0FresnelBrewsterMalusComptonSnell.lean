import Mathlib.Tactic

/-!
# Snell-Brewster Optics, Fresnel Conservation, Malus Law, and Compton Shift

Five algebraic theorems for classical and quantum optics:
1. Brewster angle orthogonality between reflected and refracted rays.
2. Fresnel normal-incidence energy conservation R + T = 1 and 1 + r = t.
3. Fresnel s-polarized amplitude-coefficient energy conservation.
4. Malus law two-polarizer transmission and 45-degree quarter intensity.
5. Compton wavelength shift bounds 0 <= dlam <= 2 * lamC.
-/

namespace J0FresnelBrewsterMalusComptonSnell

/-- At Brewster's angle (tan thetaB = n2 / n1), reflected and refracted rays are perpendicular. -/
theorem snell_brewster_perpendicular {K : Type*} [Field K]
    (n1 n2 s : K) (hs : s ≠ 0) (hs_sq : s ^ 2 = n1 ^ 2 + n2 ^ 2) :
    let sinB := n2 / s
    let cosB := n1 / s
    let sinT := n1 / s
    let cosT := n2 / s
    n1 * sinB = n2 * sinT ∧
    sinB * cosT + cosB * sinT = 1 ∧
    cosB * cosT - sinB * sinT = 0 := by
  dsimp only
  refine ⟨by ring, ?_, by ring⟩
  field_simp [hs]
  linear_combination -hs_sq

/-- Fresnel normal-incidence reflection/transmission satisfy R + T = 1 and 1 + r = t. -/
theorem fresnel_normal_incidence_conservation {K : Type*} [Field K]
    (n1 n2 : K) (hn1 : n1 ≠ 0) (hsum : n1 + n2 ≠ 0) :
    let r := (n1 - n2) / (n1 + n2)
    let t := 2 * n1 / (n1 + n2)
    1 + r = t ∧ r ^ 2 + (n2 / n1) * t ^ 2 = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [hsum]
    ring
  · field_simp [hn1, hsum]
    ring

/-- Fresnel s-polarized amplitude coefficients satisfy ts - rs = 1 and energy conservation. -/
theorem fresnel_s_pol_conservation {K : Type*} [Field K]
    (c1 c2 : K) (hc1 : c1 ≠ 0) (hsum : c1 + c2 ≠ 0) :
    let rs := (c1 - c2) / (c1 + c2)
    let ts := 2 * c1 / (c1 + c2)
    ts - rs = 1 ∧ rs ^ 2 + (c2 / c1) * ts ^ 2 = 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [hsum]
    ring
  · field_simp [hc1, hsum]
    ring

/-- Malus law: inserting a 45-degree polarizer between crossed ones passes I0 / 4. -/
theorem malus_law_three_polarizers {K : Type*} [Field K] [CharZero K]
    (I0 c : K) (hc : c ^ 2 = 1 / 2) :
    I0 * c ^ 2 * c ^ 2 = I0 / 4 ∧
    (I0 * (1 - c ^ 2) + I0 * c ^ 2 = I0) := by
  refine ⟨?_, by ring⟩
  rw [hc]
  ring

/-- Compton scattering shift dlam = lamC * (1 - cos theta) lies in [0, 2 * lamC]. -/
theorem compton_wavelength_shift_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lamC c : K) (hlam : 0 ≤ lamC) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    0 ≤ lamC * (1 - c) ∧ lamC * (1 - c) ≤ 2 * lamC := by
  constructor
  · exact mul_nonneg hlam (by linarith)
  · nlinarith

end J0FresnelBrewsterMalusComptonSnell
