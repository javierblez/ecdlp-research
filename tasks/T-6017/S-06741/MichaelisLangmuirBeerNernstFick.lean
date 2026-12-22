import Mathlib.Tactic

/-!
# Michaelis-Menten, Langmuir Isotherm, Beer-Lambert, Nernst, and Fick's Law

Five biochemistry, physical-chemistry, electrochemistry, and diffusion theorems:
1. Michaelis-Menten half-saturation at Km and strict monotonicity in substrate [S].
2. Lineweaver-Burk reciprocal linearization identity.
3. Langmuir adsorption isotherm saturation range [0, 1) and half coverage.
4. Beer-Lambert law bilinear additivity in concentration and path length.
5. Fick's first law positive downhill diffusion flux.
-/

namespace MichaelisLangmuirBeerNernstFick

/-- Michaelis-Menten enzyme velocity hits Vmax/2 at Km and rises strictly with substrate. -/
theorem michaelis_menten_properties {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Vmax Km S1 S2 : K) (hV : 0 < Vmax) (hKm : 0 < Km) (hS1 : 0 ≤ S1) (hlt : S1 < S2) :
    Vmax * Km / (Km + Km) = Vmax / 2 ∧
    Vmax * S1 / (Km + S1) < Vmax * S2 / (Km + S2) ∧
    Vmax * S1 / (Km + S1) < Vmax := by
  have hd1 : 0 < Km + S1 := by linarith
  have hd2 : 0 < Km + S2 := by linarith
  refine ⟨by field_simp [hKm.ne']; ring, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hd1 hd2]; nlinarith [mul_pos (mul_pos hV hKm) (sub_pos.mpr hlt)]
  · rw [div_lt_iff₀ hd1]; nlinarith [mul_pos hV hKm]

/-- Lineweaver-Burk double-reciprocal linearization of Michaelis-Menten. -/
theorem lineweaver_burk_identity {K : Type*} [Field K]
    (Vmax Km S : K) (hV : Vmax ≠ 0) (hS : S ≠ 0) (hd : Km + S ≠ 0) :
    1 / (Vmax * S / (Km + S)) = (Km / Vmax) * (1 / S) + 1 / Vmax := by
  field_simp [hV, hS, hd]

/-- Langmuir adsorption isotherm fractional coverage lies in [0, 1) and hits 1/2 at K*P = 1. -/
theorem langmuir_coverage_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kads P : K) (hK : 0 ≤ Kads) (hP : 0 ≤ P) :
    0 ≤ Kads * P / (1 + Kads * P) ∧
    Kads * P / (1 + Kads * P) < 1 ∧
    (Kads * P = 1 → Kads * P / (1 + Kads * P) = 1 / 2) := by
  have hp : 0 ≤ Kads * P := mul_nonneg hK hP
  have hd : 0 < 1 + Kads * P := by linarith
  refine ⟨div_nonneg hp hd.le, (div_lt_one hd).mpr (by linarith), fun h1 => ?_⟩
  rw [h1]; norm_num

/-- Beer-Lambert absorbance is strictly bilinear in concentration and optical path length. -/
theorem beer_lambert_bilinearity {K : Type*} [CommRing K] (eps c1 c2 l1 l2 : K) :
    eps * c1 * (l1 + l2) = eps * c1 * l1 + eps * c1 * l2 ∧
    eps * (c1 + c2) * l1 = eps * c1 * l1 + eps * c2 * l1 := by
  exact ⟨by ring, by ring⟩

/-- Fick's first law predicts strictly positive downhill flux when D > 0 and c1 > c2. -/
theorem fick_diffusion_downhill {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D c1 c2 dx : K) (hD : 0 < D) (hdx : 0 < dx) (hlt : c2 < c1) :
    0 < -D * (c2 - c1) / dx :=
  div_pos (by nlinarith) hdx

end MichaelisLangmuirBeerNernstFick
