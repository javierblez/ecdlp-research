import Mathlib.Tactic

/-!
# Lorentz Oscillator, Thomson Scattering, Klein-Nishina, Mott, and Rutherford

Five radiation-matter and nuclear-scattering theorems:
1. Lorentz oscillator squared denominator (w0^2 - w^2)^2 + (g * w)^2 > 0 for g * w != 0.
2. Thomson scattering cross-section c * r_e^2 is nonnegative and even in r_e.
3. Klein-Nishina forward factor 1 / (1 + x)^2 lies in (0, 1] for x >= 0.
4. Mott relativistic factor 1 - b^2 * s^2 lies in [0, 1] for b, s in [0, 1].
5. Rutherford cross-section k / E^2 strictly decreases as beam energy E > 0 increases.
-/

namespace J0LorentzOscillatorThomsonKleinNishinaMottRutherford

/-- Lorentz oscillator squared response denominator is strictly positive when g * w != 0. -/
theorem lorentz_oscillator_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w0 w g : K) (hg : g ≠ 0) (hw : w ≠ 0) :
    0 < (w0 ^ 2 - w ^ 2) ^ 2 + (g * w) ^ 2 := by
  have h1 : 0 ≤ (w0 ^ 2 - w ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 < (g * w) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hg hw)
  linarith

/-- Thomson differential cross-section c * re^2 >= 0 is even in electron radius re. -/
theorem thomson_scattering_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c re : K) (hc : 0 ≤ c) :
    0 ≤ c * re ^ 2 ∧ c * (-re) ^ 2 = c * re ^ 2 :=
  ⟨mul_nonneg hc (sq_nonneg re), by ring⟩

/-- Klein-Nishina attenuation factor 1 / (1 + x)^2 lies in (0, 1] for x >= 0. -/
theorem klein_nishina_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (hx : 0 ≤ x) :
    0 < 1 / (1 + x) ^ 2 ∧ 1 / (1 + x) ^ 2 ≤ 1 := by
  have hden : 1 ≤ (1 + x) ^ 2 := by nlinarith
  exact ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr hden⟩

/-- Mott scattering spin correction 1 - b^2 * s^2 lies in [0, 1] for b, s in [0, 1]. -/
theorem mott_factor_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (b s : K) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1 - b ^ 2 * s ^ 2 ∧ 1 - b ^ 2 * s ^ 2 ≤ 1 := by
  have hbs : 0 ≤ b ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg b) (sq_nonneg s)
  have hle1 : b ^ 2 ≤ 1 := by nlinarith
  have hle2 : s ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith, by linarith⟩

/-- Rutherford cross-section k / E^2 decreases strictly with incident energy E > 0. -/
theorem rutherford_energy_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k E1 E2 : K) (hk : 0 < k) (hE1 : 0 < E1) (hlt : E1 < E2) :
    k / E2 ^ 2 < k / E1 ^ 2 :=
  div_lt_div_of_pos_left hk (sq_pos_of_ne_zero hE1.ne') (by nlinarith)

end J0LorentzOscillatorThomsonKleinNishinaMottRutherford
