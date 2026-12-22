import Mathlib.Tactic

/-!
# Acoustic Impedance, Sound Intensity, Diffraction Limit, Dawes Limit, Fresnel Reflection

Five acoustics and wave-optics theorems:
1. Fresnel reflectance symmetry and [0, 1] bounds.
2. Acoustic impedance R + T = 1 conservation.
3. Abbe diffraction limit NA monotonicity.
4. Dawes telescope limit diameter monotonicity.
5. Sound intensity area monotonicity.
-/

namespace AcousticSoundDiffractionDawesFresnel

theorem fresnel_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    ((n1 - n2) / (n1 + n2)) ^ 2 = ((n2 - n1) / (n2 + n1)) ^ 2 ∧
      0 ≤ ((n1 - n2) / (n1 + n2)) ^ 2 ∧ ((n1 - n2) / (n1 + n2)) ^ 2 ≤ 1 := by
  have hd : 0 < n1 + n2 := by linarith
  refine ⟨by rw [show n2 - n1 = -(n1 - n2) by ring, show n2 + n1 = n1 + n2 by ring, neg_div, neg_sq],
    sq_nonneg _, ?_⟩
  rw [div_pow, div_le_one (pow_pos hd 2)]; nlinarith

theorem acoustic_conservation {K : Type*} [Field K] (z1 z2 : K) (hsum : z1 + z2 ≠ 0) :
    ((z1 - z2) / (z1 + z2)) ^ 2 + (4 * z1 * z2) / (z1 + z2) ^ 2 = 1 := by
  field_simp [hsum]; ring

theorem diffraction_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam na1 na2 : K) (hl : 0 < lam) (h1 : 0 < na1) (hlt : na1 < na2) :
    lam / (2 * na2) < lam / (2 * na1) :=
  div_lt_div_of_pos_left hl (by linarith) (by linarith)

theorem dawes_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C d1 d2 : K) (hC : 0 < C) (h1 : 0 < d1) (hlt : d1 < d2) :
    C / d2 < C / d1 :=
  div_lt_div_of_pos_left hC h1 hlt

theorem sound_area_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P a1 a2 : K) (hP : 0 < P) (ha1 : 0 < a1) (hlt : a1 < a2) :
    P / a2 < P / a1 :=
  div_lt_div_of_pos_left hP ha1 hlt

end AcousticSoundDiffractionDawesFresnel
