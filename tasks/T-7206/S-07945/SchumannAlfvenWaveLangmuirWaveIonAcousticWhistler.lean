import Mathlib.Tactic

/-!
# Schumann Resonance, Alfven Wave, Langmuir Wave, Ion-Acoustic, and Whistler

Five plasma-wave and magnetospheric-electrodynamics theorems:
1. Schumann cavity mode factor monotonicity.
2. Alfven wave dispersion nonnegativity and evenness.
3. Langmuir Bohm-Gross frequency shift.
4. Ion-acoustic speed temperature monotonicity.
5. Whistler wave density antitonicity.
-/

namespace SchumannAlfvenWaveLangmuirWaveIonAcousticWhistler

theorem schumann_mono (n1 n2 : ℕ) (hlt : n1 < n2) :
    n1 * (n1 + 1) < n2 * (n2 + 1) := by
  nlinarith

theorem alfven_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (k vA : K) : 0 ≤ k ^ 2 * vA ^ 2 ∧ (-k) ^ 2 * vA ^ 2 = k ^ 2 * vA ^ 2 :=
  ⟨mul_nonneg (sq_nonneg k) (sq_nonneg vA), by ring⟩

theorem langmuir_gt {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (wp k vt : K) (hk : k ≠ 0) (hvt : vt ≠ 0) :
    wp ^ 2 < wp ^ 2 + 3 * k ^ 2 * vt ^ 2 := by
  linarith [mul_pos (mul_pos (by norm_num : (0 : K) < 3) (sq_pos_of_ne_zero hk))
    (sq_pos_of_ne_zero hvt)]

theorem ion_acoustic_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g kB T1 T2 M : K) (hg : 0 < g) (hk : 0 < kB) (hT : T1 < T2) (hM : 0 < M) :
    g * kB * T1 / M < g * kB * T2 / M :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT (mul_pos hg hk)) hM

theorem whistler_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c B k n1 n2 : K) (hc : 0 < c) (hB : 0 < B) (hk : k ≠ 0) (hn1 : 0 < n1) (hlt : n1 < n2) :
    c * B * k ^ 2 / n2 < c * B * k ^ 2 / n1 :=
  div_lt_div_of_pos_left (mul_pos (mul_pos hc hB) (sq_pos_of_ne_zero hk)) hn1 hlt

end SchumannAlfvenWaveLangmuirWaveIonAcousticWhistler
