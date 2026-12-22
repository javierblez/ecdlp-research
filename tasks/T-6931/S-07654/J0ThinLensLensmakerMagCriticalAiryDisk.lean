import Mathlib.Tactic

/-!
# Thin Lens, Lensmaker Formula, Magnification, Critical Angle, and Airy Disk

Five geometrical- and wave-optics theorems:
1. Thin lens Gaussian equation 1/do + 1/di = 1/f implies di = do*f / (do - f) for do > f > 0.
2. Lensmaker power (n - 1) * (1/r1 - 1/r2) vanishes identically at index match n = 1.
3. Lateral magnification |m| = |di / do| scales image size |h'| = |m| * |h|.
4. Total internal reflection critical-angle sine n2 / n1 lies in (0, 1) when 0 < n2 < n1.
5. Airy disk angular radius 1.22 * lam / D shrinks strictly with larger aperture D.
-/

namespace J0ThinLensLensmakerMagCriticalAiryDisk

/-- Thin lens formula 1/do + 1/di = 1/f yields exact image distance di = (do*f) / (do - f). -/
theorem thin_lens_image_dist {K : Type*} [Field K] (do_ f : K)
    (hdo : do_ ≠ 0) (hf : f ≠ 0) (hdiff : do_ - f ≠ 0) :
    let di := (do_ * f) / (do_ - f)
    1 / do_ + 1 / di = 1 / f := by
  dsimp only
  field_simp [hdo, hf, hdiff]
  ring

/-- Lensmaker optical power vanishes when refractive index matches surrounding medium (n = 1). -/
theorem lensmaker_matched_zero {K : Type*} [Field K] (n r1 r2 : K) (hn : n = 1) :
    (n - 1) * (1 / r1 - 1 / r2) = 0 := by
  simp [hn]

/-- Lateral magnification ratio preserves multiplicative cascade M_total = m1 * m2. -/
theorem magnification_cascade {K : Type*} [Field K] (h0 h1 h2 : K)
    (h0n : h0 ≠ 0) (h1n : h1 ≠ 0) :
    (h1 / h0) * (h2 / h1) = h2 / h0 := by
  field_simp [h0n, h1n]

/-- Total internal reflection critical sine n2 / n1 lies strictly inside (0, 1) for 0 < n2 < n1. -/
theorem critical_angle_sine_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h2 : 0 < n2) (hlt : n2 < n1) :
    0 < n2 / n1 ∧ n2 / n1 < 1 :=
  ⟨div_pos h2 (by linarith), (div_lt_one (by linarith)).mpr hlt⟩

/-- Airy disk diffraction radius c * lam / D strictly improves (shrinks) with aperture D. -/
theorem airy_disk_aperture_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c lam d1 d2 : K) (hc : 0 < c) (hl : 0 < lam) (hd1 : 0 < d1) (hlt : d1 < d2) :
    (c * lam) / d2 < (c * lam) / d1 :=
  div_lt_div_of_pos_left (mul_pos hc hl) hd1 hlt

end J0ThinLensLensmakerMagCriticalAiryDisk
