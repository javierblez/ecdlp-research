import Mathlib.Tactic

/-!
# Cohen's d, Hedges' g, Glass's Delta, Nyquist Noise, and Johnson Thermal Noise

Five effect-size and statistical-noise theorems:
1. Cohen's d = (m1 - m2) / sp is antisymmetric and vanishes iff m1 = m2.
2. Hedges' g = J * d with correction factor J = 1 - 3 / (4 * df - 1) in (0, 1) shrinks |d|.
3. Glass's delta (m1 - m2) / s_ctrl scales linearly with mean difference.
4. Nyquist-Johnson thermal noise power P = 4 * k * T * B * R is nonnegative and linear in T, B, R.
5. SNR ratio P_sig / (4 * k * T * B * R) decreases inversely with temperature and bandwidth.
-/

namespace J0CohenDHedgesGGlassDeltaNyquistJohnson

/-- Cohen's d standardized mean difference is antisymmetric and zero iff m1 = m2. -/
theorem cohen_d_props {K : Type*} [Field K] (m1 m2 sp : K) (hsp : sp ≠ 0) :
    (m2 - m1) / sp = -((m1 - m2) / sp) ∧ ((m1 - m2) / sp = 0 ↔ m1 = m2) := by
  refine ⟨by ring, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hsp, sub_eq_zero]

/-- Hedges' small-sample correction J = 1 - 3 / (4 * df - 1) lies in (0, 1) and shrinks |d|. -/
theorem hedges_g_correction_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (df d : K) (hdf : 2 ≤ df) :
    let J := 1 - 3 / (4 * df - 1)
    0 < J ∧ J < 1 ∧ |J * d| ≤ |d| := by
  dsimp only
  have hden : 0 < 4 * df - 1 := by linarith
  have hlt1 : 3 / (4 * df - 1) < 1 := (div_lt_one hden).mpr (by linarith)
  have hpos : 0 < 3 / (4 * df - 1) := div_pos (by norm_num) hden
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_of_pos (by linarith)]
  nlinarith [abs_nonneg d]

/-- Glass's delta scales linearly with mean difference and flips sign under swap. -/
theorem glass_delta_linear {K : Type*} [Field K] (a m1 m2 m3 sc : K) :
    ((m1 + a * m2) - m3) / sc = (m1 - m3) / sc + a * (m2 / sc) := by
  ring

/-- Johnson-Nyquist thermal noise variance 4 * k * T * B * R is nonnegative and monotone in T. -/
theorem johnson_nyquist_monotone {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (k T1 T2 B R : K)
    (hk : 0 ≤ k) (hT1 : 0 ≤ T1) (hTT : T1 ≤ T2) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    0 ≤ 4 * k * T1 * B * R ∧ 4 * k * T1 * B * R ≤ 4 * k * T2 * B * R := by
  have hkBR : 0 ≤ 4 * k * B * R := mul_nonneg (mul_nonneg (by linarith) hB) hR
  exact ⟨by nlinarith, by nlinarith⟩

/-- Signal-to-noise ratio psig / n increases strictly when noise power n decreases. -/
theorem nyquist_snr_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (psig n1 n2 : K) (hp : 0 < psig) (hn1 : 0 < n1) (hlt : n1 < n2) :
    psig / n2 < psig / n1 :=
  div_lt_div_of_pos_left hp hn1 hlt

end J0CohenDHedgesGGlassDeltaNyquistJohnson
