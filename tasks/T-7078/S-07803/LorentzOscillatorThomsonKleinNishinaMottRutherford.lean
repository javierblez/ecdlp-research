import Mathlib.Tactic

/-!
# Lorentz Oscillator, Thomson Scattering, Klein-Nishina, Mott, and Rutherford

Five radiation-matter and nuclear-scattering theorems:
1. Lorentz oscillator denominator positivity.
2. Thomson cross-section nonnegativity and evenness.
3. Klein-Nishina forward factor bounds.
4. Mott relativistic spin correction bounds.
5. Rutherford cross-section energy antitonicity.
-/

namespace LorentzOscillatorThomsonKleinNishinaMottRutherford

theorem lorentz_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w0 w g : K) (hg : g ≠ 0) (hw : w ≠ 0) :
    0 < (w0 ^ 2 - w ^ 2) ^ 2 + (g * w) ^ 2 := by
  linarith [sq_nonneg (w0 ^ 2 - w ^ 2), sq_pos_of_ne_zero (mul_ne_zero hg hw)]

theorem thomson_even {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c re : K) (hc : 0 ≤ c) : 0 ≤ c * re ^ 2 ∧ c * (-re) ^ 2 = c * re ^ 2 :=
  ⟨mul_nonneg hc (sq_nonneg re), by ring⟩

theorem kn_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (hx : 0 ≤ x) : 0 < 1 / (1 + x) ^ 2 ∧ 1 / (1 + x) ^ 2 ≤ 1 := by
  have hden : 1 ≤ (1 + x) ^ 2 := by nlinarith
  exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr hden⟩

theorem mott_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (b s : K) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1 - b ^ 2 * s ^ 2 ∧ 1 - b ^ 2 * s ^ 2 ≤ 1 := by
  have hle1 : b ^ 2 ≤ 1 := by nlinarith
  have hle2 : s ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg b, sq_nonneg s], by nlinarith [sq_nonneg b, sq_nonneg s]⟩

theorem rutherford_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k E1 E2 : K) (hk : 0 < k) (hE1 : 0 < E1) (hlt : E1 < E2) :
    k / E2 ^ 2 < k / E1 ^ 2 :=
  div_lt_div_of_pos_left hk (sq_pos_of_ne_zero hE1.ne') (by nlinarith)

end LorentzOscillatorThomsonKleinNishinaMottRutherford
