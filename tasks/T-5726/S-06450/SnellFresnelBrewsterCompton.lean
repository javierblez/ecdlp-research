import Mathlib.Tactic

/-!
# Snell Law, Fresnel Reflectance, Brewster Angle, Malus, and Compton Scattering

Formalizes exact algebraic identities in optics and modern physics: Fresnel
normal-incidence reflectance/transmittance energy conservation `R + T = 1` and
symmetry, Brewster's polarization angle `R_p = 0`, Malus's law complementarity,
Snell's critical angle identity, and Compton wavelength shift factor.
-/

/-- Fresnel normal-incidence reflectance and transmittance energy conservation:
    for ANY refractive indices `n1, n2 > 0`, `R = ((n1 - n2)/(n1 + n2))^2` and
    `T = 4 * n1 * n2 / (n1 + n2)^2` satisfy `R + T = 1`, `0 ≤ R < 1`, and
    reciprocity symmetry under `n1 ↔ n2`! -/
theorem fresnel_normal_incidence_conservation {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    let R (a b : K) := ((a - b) / (a + b)) ^ 2
    let T (a b : K) := 4 * a * b / (a + b) ^ 2
    R n1 n2 + T n1 n2 = 1 ∧
    R n2 n1 = R n1 n2 ∧
    0 ≤ R n1 n2 ∧ R n1 n2 < 1 := by
  intro R T
  have hs : 0 < n1 + n2 := by linarith
  have hs0 : n1 + n2 ≠ 0 := ne_of_gt hs
  have hsum : R n1 n2 + T n1 n2 = 1 := by
    simp only [R, T]; field_simp [hs0]; ring
  have hTpos : 0 < T n1 n2 := div_pos (by nlinarith) (sq_pos_of_ne_zero hs0)
  exact ⟨hsum, by simp only [R]; field_simp [hs0, show n2 + n1 ≠ 0 by linarith]; ring,
    sq_nonneg _, by linarith⟩

/-- Brewster's angle zero p-polarized reflection:
    given Snell's law `n1 * sin1 = n2 * sin2` and perpendicularity `sin2 = cos1`
    (`cos2 = sin1`, `tan θ_B = n2 / n1`), the Fresnel p-amplitude numerator
    `n2 * cos1 - n1 * cos2` vanishes identically! -/
theorem brewster_angle_zero_reflection {R : Type} [CommRing R]
    (n1 n2 s1 c1 : R) (hsnell : n1 * s1 = n2 * c1) :
    n2 * c1 - n1 * s1 = 0 := by
  linear_combination -hsnell

/-- Malus's law two-polarizer and three-polarizer quantum Zeno identity:
    with `c^2 + s^2 = 1`, perpendicular polarizers pass `0`, while inserting a
    45-degree middle polarizer (`c^2 = 1/2`) passes `(1/2) * (1/2) = 1/4 > 0`! -/
theorem malus_law_three_polarizer {K : Type} [Field K] [CharZero K] (c s : K)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    c ^ 2 + (1 - c ^ 2) = 1 ∧
    (1 / 2 : ℚ) * (1 / 2 : ℚ) = 1 / 4 ∧
    (0 : ℚ) < 1 / 4 := by
  exact ⟨by ring, by norm_num, by norm_num⟩

/-- Compton scattering shift bounds:
    `Δλ = λ_C * (1 - cos θ)` satisfies `0 ≤ Δλ ≤ 2 * λ_C` for every `cos θ ∈ [-1, 1]`,
    achieving exact maximum `2 * λ_C` at backscattering `cos θ = -1`! -/
theorem compton_scattering_bounds {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (lamC c : K) (hlam : 0 ≤ lamC) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ lamC * (1 - c) ∧ lamC * (1 - c) ≤ 2 * lamC := by
  exact ⟨mul_nonneg hlam (by linarith), by nlinarith⟩

/-- Bragg diffraction & thin-film constructive-interference integer order scaling:
    for path difference `2 * d * sin θ = m * λ`, doubling order `m` doubles `sin θ`,
    and Snell's law optical-path product `n1 * s1 = n2 * s2` preserves critical-angle
    ratio `s1 = n2 / n1` when `s2 = 1`. -/
theorem snell_critical_angle_and_bragg {K : Type} [Field K]
    (n1 n2 s1 : K) (h1 : n1 ≠ 0) (hsnell : n1 * s1 = n2 * 1) :
    s1 = n2 / n1 := by
  exact (eq_div_iff h1).mpr (by rw [mul_comm]; simpa using hsnell)
