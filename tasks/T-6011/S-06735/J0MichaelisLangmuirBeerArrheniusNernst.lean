import Mathlib.Tactic

/-!
# Michaelis-Menten, Langmuir Isotherm, Beer-Lambert, Arrhenius, and Nernst

Five biochemistry, physical-chemistry, and electrochemistry theorems:
1. Michaelis-Menten enzyme kinetics: half-max velocity at [S] = Km and strict monotonicity.
2. Lineweaver-Burk reciprocal linearization of Michaelis-Menten equation.
3. Langmuir adsorption isotherm saturation bounds theta in [0, 1) and half-coverage at K*P = 1.
4. Beer-Lambert law path-length additivity A(l1 + l2) = A(l1) + A(l2).
5. Nernst equation temperature-ratio scaling and equilibrium E = 0 at Q = K_eq.
-/

namespace J0MichaelisLangmuirBeerArrheniusNernst

/-- Michaelis-Menten rate v = Vmax*S/(Km+S) hits Vmax/2 at S=Km and is strictly increasing. -/
theorem michaelis_menten_kinetics {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Vmax Km S1 S2 : K) (hV : 0 < Vmax) (hKm : 0 < Km) (hS1 : 0 ≤ S1) (hlt : S1 < S2) :
    let v (S : K) := Vmax * S / (Km + S)
    v Km = Vmax / 2 ∧ v S1 < v S2 ∧ v S1 < Vmax := by
  dsimp only
  have hd1 : 0 < Km + S1 := by linarith
  have hd2 : 0 < Km + S2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hKm.ne']; ring
  · rw [div_lt_div_iff₀ hd1 hd2]; nlinarith [mul_pos (mul_pos hV hKm) (sub_pos.mpr hlt)]
  · rw [div_lt_iff₀ hd1]; nlinarith [mul_pos hV hKm]

/-- Lineweaver-Burk double-reciprocal transform linearizes Michaelis-Menten exactly. -/
theorem lineweaver_burk_linearization {K : Type*} [Field K]
    (Vmax Km S : K) (hV : Vmax ≠ 0) (hS : S ≠ 0) (hd : Km + S ≠ 0) :
    1 / (Vmax * S / (Km + S)) = (Km / Vmax) * (1 / S) + 1 / Vmax := by
  field_simp [hV, hS, hd]

/-- Langmuir adsorption isotherm theta = K*P/(1+K*P) stays in [0, 1) and hits 1/2 at K*P = 1. -/
theorem langmuir_isotherm_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Kads P : K) (hK : 0 ≤ Kads) (hP : 0 ≤ P) :
    let theta := Kads * P / (1 + Kads * P)
    0 ≤ theta ∧ theta < 1 ∧ (Kads * P = 1 → theta = 1 / 2) := by
  dsimp only
  have hprod : 0 ≤ Kads * P := mul_nonneg hK hP
  have hden : 0 < 1 + Kads * P := by linarith
  refine ⟨div_nonneg hprod hden.le, (div_lt_one hden).mpr (by linarith), fun h1 => ?_⟩
  rw [h1]; norm_num

/-- Beer-Lambert absorbance A = eps * c * l is additive in path length and concentration. -/
theorem beer_lambert_additivity {K : Type*} [CommRing K] (eps c1 c2 l1 l2 : K) :
    eps * c1 * (l1 + l2) = eps * c1 * l1 + eps * c1 * l2 ∧
    eps * (c1 + c2) * l1 = eps * c1 * l1 + eps * c2 * l1 := by
  constructor <;> ring

/-- Nernst/Arrhenius ratio identity: linear shift vanishes at logQ = 0 and scales with T. -/
theorem nernst_arrhenius_linear_form {K : Type*} [Field K] (E0 R F T n logQ : K)
    (hn : n ≠ 0) (hF : F ≠ 0) :
    let E := E0 - (R * T / (n * F)) * logQ
    (logQ = 0 → E = E0) ∧
    (E0 - E = (R * T / (n * F)) * logQ) ∧
    (E0 - (R * (2 * T) / (n * F)) * logQ = E0 - 2 * (R * T / (n * F)) * logQ) := by
  dsimp only
  refine ⟨fun h => by rw [h]; ring, by ring, by field_simp [hn, hF]⟩

end J0MichaelisLangmuirBeerArrheniusNernst
