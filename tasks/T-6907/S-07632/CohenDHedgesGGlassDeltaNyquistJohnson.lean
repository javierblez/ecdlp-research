import Mathlib.Tactic

/-!
# Cohen's d, Hedges' g, Glass's Delta, Nyquist Noise, and Johnson Thermal Noise

Five effect-size and statistical-noise theorems:
1. Cohen's d antisymmetry and zero iff equal.
2. Hedges' g correction factor bounds and shrinkage.
3. Glass's delta linearity.
4. Johnson-Nyquist thermal noise monotonicity.
5. SNR monotonicity under noise reduction.
-/

namespace CohenDHedgesGGlassDeltaNyquistJohnson

theorem cohen_d_sym {K : Type*} [Field K] (m1 m2 sp : K) (hsp : sp ≠ 0) :
    (m2 - m1) / sp = -((m1 - m2) / sp) ∧ ((m1 - m2) / sp = 0 ↔ m1 = m2) :=
  ⟨by ring, by rw [div_eq_zero_iff, or_iff_left hsp, sub_eq_zero]⟩

theorem hedges_g_shrink {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (df d : K) (hdf : 2 ≤ df) :
    let J := 1 - 3 / (4 * df - 1)
    0 < J ∧ J < 1 ∧ |J * d| ≤ |d| := by
  dsimp only
  have hden : 0 < 4 * df - 1 := by linarith
  have hlt1 : 3 / (4 * df - 1) < 1 := (div_lt_one hden).mpr (by linarith)
  have hpos : 0 < 3 / (4 * df - 1) := div_pos (by norm_num) hden
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg d]

theorem glass_delta_lin {K : Type*} [Field K] (a m1 m2 m3 sc : K) :
    ((m1 + a * m2) - m3) / sc = (m1 - m3) / sc + a * (m2 / sc) := by
  ring

theorem johnson_mono {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (k T1 T2 B R : K)
    (hk : 0 ≤ k) (hT1 : 0 ≤ T1) (hTT : T1 ≤ T2) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    0 ≤ 4 * k * T1 * B * R ∧ 4 * k * T1 * B * R ≤ 4 * k * T2 * B * R := by
  have hkBR : 0 ≤ 4 * k * B * R := mul_nonneg (mul_nonneg (by linarith) hB) hR
  exact ⟨by nlinarith, by nlinarith⟩

theorem snr_inv_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (psig n1 n2 : K) (hp : 0 < psig) (hn1 : 0 < n1) (hlt : n1 < n2) :
    psig / n2 < psig / n1 :=
  div_lt_div_of_pos_left hp hn1 hlt

end CohenDHedgesGGlassDeltaNyquistJohnson
