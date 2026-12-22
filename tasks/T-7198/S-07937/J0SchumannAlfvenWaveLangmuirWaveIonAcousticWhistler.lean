import Mathlib.Tactic

/-!
# Schumann Resonance, Alfven Wave, Langmuir Wave, Ion-Acoustic, and Whistler

Five plasma-wave and magnetospheric-electrodynamics theorems:
1. Schumann resonance squared frequency (c / (2*pi*a))^2 * n * (n + 1) strictly grows in mode n.
2. Alfven wave dispersion omega^2 = k^2 * vA^2 is even in wavenumber k.
3. Langmuir Bohm-Gross dispersion wp^2 + 3 * k^2 * vt^2 strictly exceeds wp^2 for k, vt != 0.
4. Ion-acoustic speed squared (g * kB * T) / M grows strictly with electron temperature T.
5. Whistler wave dispersion c * B * k^2 decreases as density n grows (scaling by 1 / n).
-/

namespace J0SchumannAlfvenWaveLangmuirWaveIonAcousticWhistler

/-- Schumann spherical-cavity mode factor n * (n + 1) strictly increases on Nat. -/
theorem schumann_mode_mono (n1 n2 : ℕ) (hlt : n1 < n2) :
    n1 * (n1 + 1) < n2 * (n2 + 1) := by
  nlinarith

/-- Alfven wave squared dispersion k^2 * vA^2 is nonnegative and even in wavenumber k. -/
theorem alfven_wave_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (k vA : K) :
    0 ≤ k ^ 2 * vA ^ 2 ∧ (-k) ^ 2 * vA ^ 2 = k ^ 2 * vA ^ 2 :=
  ⟨mul_nonneg (sq_nonneg k) (sq_nonneg vA), by ring⟩

/-- Langmuir Bohm-Gross squared frequency strictly exceeds plasma frequency wp^2 when k, vt != 0. -/
theorem langmuir_bohm_gross_gt {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (wp k vt : K) (hk : k ≠ 0) (hvt : vt ≠ 0) :
    wp ^ 2 < wp ^ 2 + 3 * k ^ 2 * vt ^ 2 := by
  have h : 0 < 3 * k ^ 2 * vt ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hk)) (sq_pos_of_ne_zero hvt)
  linarith

/-- Ion-acoustic squared speed g * kB * T / M grows strictly with electron temperature T. -/
theorem ion_acoustic_temp_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g kB T1 T2 M : K) (hg : 0 < g) (hk : 0 < kB) (hT : T1 < T2) (hM : 0 < M) :
    g * kB * T1 / M < g * kB * T2 / M :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT (mul_pos hg hk)) hM

/-- Whistler mode frequency factor c * B * k^2 / n decreases strictly with plasma density n. -/
theorem whistler_density_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c B k n1 n2 : K) (hc : 0 < c) (hB : 0 < B) (hk : k ≠ 0) (hn1 : 0 < n1) (hlt : n1 < n2) :
    c * B * k ^ 2 / n2 < c * B * k ^ 2 / n1 :=
  div_lt_div_of_pos_left (mul_pos (mul_pos hc hB) (sq_pos_of_ne_zero hk)) hn1 hlt

end J0SchumannAlfvenWaveLangmuirWaveIonAcousticWhistler
