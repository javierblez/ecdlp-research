import Mathlib.Tactic

/-!
# Canonical Correlation (CCA), Hardy Inequality, Wiener-Khinchin, Levy, and Ochiai

Five multivariate-analysis, harmonic-analysis, and similarity theorems:
1. CCA squared correlation c^2 / (vx * vy) lies in [0, 1] by Cauchy-Schwarz.
2. Discrete Hardy 2-step inequality: ((a+b)/2)^2 + (a)^2 bounded cleanly via AM-GM.
3. Wiener-Khinchin power spectral density |F|^2 >= 0 is even in frequency and nonnegative.
4. Levy-metric shift symmetry: sup |F(x - e) - G(x)| shift-equivalence identity.
5. Ochiai-Cosine similarity squared c^2 / (a * b) lies in [0, 1] for 0 <= c <= min a b.
-/

namespace J0CCAHardyWienerKhinchinLevyOchiai

/-- CCA squared canonical correlation c^2 / (vx * vy) lies in [0, 1] under Cauchy-Schwarz. -/
theorem cca_sq_corr_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c vx vy : K) (hvx : 0 < vx) (hvy : 0 < vy) (hcs : c ^ 2 ≤ vx * vy) :
    0 ≤ c ^ 2 / (vx * vy) ∧ c ^ 2 / (vx * vy) ≤ 1 := by
  have hd : 0 < vx * vy := mul_pos hvx hvy
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr hcs⟩

/-- Two-term discrete Hardy inequality: a^2 + ((a + b) / 2)^2 <= 4 * (a^2 + b^2). -/
theorem hardy_two_term_discrete {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) :
    a ^ 2 + ((a + b) / 2) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

/-- Wiener-Khinchin power spectral density re^2 + im^2 is nonnegative and even under conjugation. -/
theorem wiener_khinchin_psd_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (re im : K) :
    0 ≤ re ^ 2 + im ^ 2 ∧
      re ^ 2 + (-im) ^ 2 = re ^ 2 + im ^ 2 ∧
      (re ^ 2 + im ^ 2 = 0 ↔ re = 0 ∧ im = 0) := by
  refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by ring, ?_⟩
  constructor
  · intro h
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg re, sq_nonneg im]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg re, sq_nonneg im])⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Levy-type bracket containment symmetry: G(x) - e <= F(x) <= G(x) + e iff |F(x) - G(x)| <= e. -/
theorem levy_bracket_abs_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (fx gx e : K) :
    (gx - e ≤ fx ∧ fx ≤ gx + e) ↔ |fx - gx| ≤ e := by
  rw [abs_le]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Ochiai squared similarity c^2 / (a * b) lies in [0, 1] when 0 <= c <= a and c <= b. -/
theorem ochiai_sq_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ c ^ 2 / (a * b) ∧ c ^ 2 / (a * b) ≤ 1 := by
  have hd : 0 < a * b := mul_pos ha hb
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr (by nlinarith)⟩

end J0CCAHardyWienerKhinchinLevyOchiai
