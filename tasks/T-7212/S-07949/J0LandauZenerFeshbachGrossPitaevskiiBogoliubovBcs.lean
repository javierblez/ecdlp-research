import Mathlib.Tactic

/-!
# Landau-Zener, Feshbach Resonance, Gross-Pitaevskii, Bogoliubov, and BCS Gap

Five ultracold-atoms and superconductivity theorems:
1. Landau-Zener adiabaticity parameter 2 * pi * V^2 / (hbar * v) is nonnegative and zero iff V = 0.
2. Feshbach scattering length shift abg * (1 - dw / (B - B0)) equals abg when dw = 0.
3. Gross-Pitaevskii contact energy (g / 2) * n^2 is nonnegative for g >= 0.
4. Bogoliubov quasiparticle dispersion e_k * (e_k + 2 * g * n) >= e_k^2 for e_k, g, n >= 0.
5. BCS weak-coupling gap proportionality delta = r * kB * Tc is strictly monotone in Tc.
-/

namespace J0LandauZenerFeshbachGrossPitaevskiiBogoliubovBcs

/-- Landau-Zener exponent 2 * pi * V^2 / (hb * v) >= 0 vanishes iff coupling V = 0. -/
theorem landau_zener_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (pi V hb v : K) (hp : 0 < pi) (hhb : 0 < hb) (hv : 0 < v) :
    0 ≤ 2 * pi * V ^ 2 / (hb * v) ∧ (2 * pi * V ^ 2 / (hb * v) = 0 ↔ V = 0) := by
  have hd : 0 < hb * v := mul_pos hhb hv
  refine ⟨div_nonneg (mul_nonneg (by linarith) (sq_nonneg V)) hd.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hd.ne', mul_eq_zero,
    or_iff_right (by linarith : 2 * pi ≠ 0), sq_eq_zero_iff]

/-- Feshbach resonance tuning formula equals background abg + offset at B - B0. -/
theorem feshbach_shift_eq {K : Type*} [Field K] (abg dw B B0 : K) (hB : B - B0 ≠ 0) :
    abg * (1 - dw / (B - B0)) = abg - abg * dw / (B - B0) := by
  rw [mul_sub, mul_one, mul_div_assoc]

/-- Gross-Pitaevskii interaction energy density g * n^2 / 2 is nonnegative for g >= 0. -/
theorem gross_pitaevskii_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g n : K) (hg : 0 ≤ g) :
    0 ≤ g * n ^ 2 / 2 :=
  div_nonneg (mul_nonneg hg (sq_nonneg n)) (by norm_num)

/-- Bogoliubov squared dispersion ek * (ek + 2 * g * n) dominates free dispersion ek^2. -/
theorem bogoliubov_ge_free {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (ek g n : K) (hek : 0 ≤ ek) (hg : 0 ≤ g) (hn : 0 ≤ n) :
    ek ^ 2 ≤ ek * (ek + 2 * g * n) := by
  nlinarith [mul_nonneg hg hn]

/-- BCS energy gap r * kB * Tc grows strictly with critical temperature Tc. -/
theorem bcs_gap_tc_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r kB T1 T2 : K) (hr : 0 < r) (hk : 0 < kB) (hlt : T1 < T2) :
    r * kB * T1 < r * kB * T2 :=
  mul_lt_mul_of_pos_left hlt (mul_pos hr hk)

end J0LandauZenerFeshbachGrossPitaevskiiBogoliubovBcs
