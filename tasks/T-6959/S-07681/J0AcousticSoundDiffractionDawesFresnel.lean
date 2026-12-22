import Mathlib.Tactic

/-!
# Acoustic Impedance, Sound Intensity, Diffraction Limit, Dawes Limit, Fresnel Reflection

Five acoustics and wave-optics theorems:
1. Fresnel normal-incidence reflectance R = ((n1 - n2) / (n1 + n2))^2 lies in [0, 1].
2. Acoustic intensity transmittance T = 1 - R equals 4 * z1 * z2 / (z1 + z2)^2.
3. Abbe diffraction limit lam / (2 * NA) shrinks strictly with numerical aperture NA.
4. Dawes telescope resolution limit 11.6 / D decreases strictly with objective diameter D.
5. Sound intensity P / A decreases strictly as wave-front area A expands.
-/

namespace J0AcousticSoundDiffractionDawesFresnel

/-- Fresnel normal reflectance ((n1 - n2) / (n1 + n2))^2 lies in [0, 1] and is symmetric. -/
theorem fresnel_reflectance_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    let R (a b : K) := ((a - b) / (a + b)) ^ 2
    R n1 n2 = R n2 n1 ∧ 0 ≤ R n1 n2 ∧ R n1 n2 ≤ 1 := by
  dsimp only
  have hd : 0 < n1 + n2 := by linarith
  refine ⟨by rw [show n2 - n1 = -(n1 - n2) by ring, show n2 + n1 = n1 + n2 by ring, neg_div, neg_sq],
    sq_nonneg _, ?_⟩
  rw [div_pow, div_le_one (pow_pos hd 2)]
  nlinarith

/-- Acoustic intensity conservation: R + T = 1 where R = ((z1-z2)/(z1+z2))^2, T = 4*z1*z2/(z1+z2)^2. -/
theorem acoustic_impedance_conservation {K : Type*} [Field K] (z1 z2 : K) (hsum : z1 + z2 ≠ 0) :
    ((z1 - z2) / (z1 + z2)) ^ 2 + (4 * z1 * z2) / (z1 + z2) ^ 2 = 1 := by
  field_simp [hsum]
  ring

/-- Abbe diffraction limit lam / (2 * na) improves strictly as numerical aperture grows. -/
theorem diffraction_limit_na_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam na1 na2 : K) (hl : 0 < lam) (h1 : 0 < na1) (hlt : na1 < na2) :
    lam / (2 * na2) < lam / (2 * na1) :=
  div_lt_div_of_pos_left hl (by linarith) (by linarith)

/-- Dawes telescope resolution limit C / D shrinks strictly with larger aperture diameter D. -/
theorem dawes_limit_diameter_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C d1 d2 : K) (hC : 0 < C) (h1 : 0 < d1) (hlt : d1 < d2) :
    C / d2 < C / d1 :=
  div_lt_div_of_pos_left hC h1 hlt

/-- Sound intensity P / A drops strictly when wavefront area A expands for P > 0. -/
theorem sound_intensity_area_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P a1 a2 : K) (hP : 0 < P) (ha1 : 0 < a1) (hlt : a1 < a2) :
    P / a2 < P / a1 :=
  div_lt_div_of_pos_left hP ha1 hlt

end J0AcousticSoundDiffractionDawesFresnel
