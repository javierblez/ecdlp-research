import Mathlib.Tactic

/-!
# Miller Effect, Nyquist Noise, Shot Noise, Friis Noise, and Friis Transmission

Five analog-circuit, RF-engineering, and statistical-noise theorems:
1. Miller multiplied capacitance C * (1 + A) strictly exceeds C when C, A > 0.
2. Johnson-Nyquist noise power 4 * kB * T * R * B grows strictly with bandwidth B.
3. Schottky shot-noise variance 2 * q * I * B is additive in DC current I.
4. Friis cascaded noise factor F1 + (F2 - 1) / G1 satisfies F1 <= F_tot for F2 >= 1, G1 > 0.
5. Friis free-space received power Pt * Gt * Gr * (lam / (4*pi*R))^2 drops with distance R.
-/

namespace J0MillerNyquistShotNoiseFriisNoiseTransm

/-- Miller effect input capacitance C * (1 + Av) strictly exceeds C for C, Av > 0. -/
theorem miller_cap_gt {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C Av : K) (hC : 0 < C) (hA : 0 < Av) :
    C < C * (1 + Av) := by
  nlinarith

/-- Nyquist thermal noise PSD 4 * kB * T * R * B grows strictly with bandwidth B. -/
theorem nyquist_noise_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (kB T R B1 B2 : K) (hk : 0 < kB) (hT : 0 < T) (hR : 0 < R) (hB : B1 < B2) :
    4 * kB * T * R * B1 < 4 * kB * T * R * B2 :=
  mul_lt_mul_of_pos_left hB (mul_pos (mul_pos (by linarith) hT) hR)

/-- Shot-noise variance 2 * q * I * B is linear in bias current I. -/
theorem shot_noise_add {K : Type*} [CommRing K] (q I1 I2 B : K) :
    2 * q * (I1 + I2) * B = 2 * q * I1 * B + 2 * q * I2 * B := by
  ring

/-- Friis noise cascade F1 + (F2 - 1) / G1 >= F1 for passive/active stage F2 >= 1, G1 > 0. -/
theorem friis_noise_ge_first {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F1 F2 G1 : K) (hF2 : 1 ≤ F2) (hG1 : 0 < G1) :
    F1 ≤ F1 + (F2 - 1) / G1 := by
  linarith [div_nonneg (by linarith : (0 : K) ≤ F2 - 1) hG1.le]

/-- Friis transmission received power Pt * Gt * Gr / R^2 decreases strictly with range R. -/
theorem friis_range_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P R1 R2 : K) (hP : 0 < P) (hR1 : 0 < R1) (hlt : R1 < R2) :
    P / R2 ^ 2 < P / R1 ^ 2 :=
  div_lt_div_of_pos_left hP (sq_pos_of_ne_zero hR1.ne') (by nlinarith)

end J0MillerNyquistShotNoiseFriisNoiseTransm
