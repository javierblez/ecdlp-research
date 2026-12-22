import Mathlib.Tactic

/-!
# Canonical Correlation (CCA), Hardy Inequality, Wiener-Khinchin, Levy, and Ochiai

Five multivariate-analysis, harmonic-analysis, and similarity theorems:
1. CCA squared correlation bounds.
2. Two-term discrete Hardy inequality.
3. Wiener-Khinchin power spectral density properties.
4. Levy bracket equivalence.
5. Ochiai squared similarity bounds.
-/

namespace CCAHardyWienerKhinchinLevyOchiai

theorem cca_corr_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c vx vy : K) (hvx : 0 < vx) (hvy : 0 < vy) (hcs : c ^ 2 ≤ vx * vy) :
    0 ≤ c ^ 2 / (vx * vy) ∧ c ^ 2 / (vx * vy) ≤ 1 := by
  have hd : 0 < vx * vy := mul_pos hvx hvy
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr hcs⟩

theorem hardy_two_term {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) :
    a ^ 2 + ((a + b) / 2) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem wk_psd_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (re im : K) :
    0 ≤ re ^ 2 + im ^ 2 ∧
      re ^ 2 + (-im) ^ 2 = re ^ 2 + im ^ 2 ∧
      (re ^ 2 + im ^ 2 = 0 ↔ re = 0 ∧ im = 0) :=
  ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by ring,
    ⟨fun h => ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg re, sq_nonneg im]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg re, sq_nonneg im])⟩,
      fun ⟨h1, h2⟩ => by simp [h1, h2]⟩⟩

theorem levy_bracket_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (fx gx e : K) :
    (gx - e ≤ fx ∧ fx ≤ gx + e) ↔ |fx - gx| ≤ e := by
  rw [abs_le]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

theorem ochiai_sq_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ c ^ 2 / (a * b) ∧ c ^ 2 / (a * b) ≤ 1 := by
  have hd : 0 < a * b := mul_pos ha hb
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr (by nlinarith)⟩

end CCAHardyWienerKhinchinLevyOchiai
