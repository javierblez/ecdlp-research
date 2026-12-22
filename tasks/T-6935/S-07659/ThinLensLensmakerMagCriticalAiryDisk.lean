import Mathlib.Tactic

/-!
# Thin Lens, Lensmaker Formula, Magnification, Critical Angle, and Airy Disk

Five geometrical- and wave-optics theorems:
1. Thin lens image-distance identity.
2. Lensmaker power vanishes at index match n = 1.
3. Magnification cascade multiplicativity.
4. Critical-angle sine lies in (0, 1).
5. Airy disk shrinks with larger aperture.
-/

namespace ThinLensLensmakerMagCriticalAiryDisk

theorem thin_lens_eq {K : Type*} [Field K] (do_ f : K)
    (hdo : do_ ≠ 0) (hf : f ≠ 0) (hdiff : do_ - f ≠ 0) :
    1 / do_ + 1 / ((do_ * f) / (do_ - f)) = 1 / f := by
  field_simp [hdo, hf, hdiff]; ring

theorem lensmaker_zero {K : Type*} [Field K] (n r1 r2 : K) (hn : n = 1) :
    (n - 1) * (1 / r1 - 1 / r2) = 0 := by
  simp [hn]

theorem mag_cascade {K : Type*} [Field K] (h0 h1 h2 : K)
    (h0n : h0 ≠ 0) (h1n : h1 ≠ 0) : (h1 / h0) * (h2 / h1) = h2 / h0 := by
  field_simp [h0n, h1n]

theorem critical_sine_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h2 : 0 < n2) (hlt : n2 < n1) :
    0 < n2 / n1 ∧ n2 / n1 < 1 :=
  ⟨div_pos h2 (by linarith), (div_lt_one (by linarith)).mpr hlt⟩

theorem airy_disk_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c lam d1 d2 : K) (hc : 0 < c) (hl : 0 < lam) (hd1 : 0 < d1) (hlt : d1 < d2) :
    (c * lam) / d2 < (c * lam) / d1 :=
  div_lt_div_of_pos_left (mul_pos hc hl) hd1 hlt

end ThinLensLensmakerMagCriticalAiryDisk
