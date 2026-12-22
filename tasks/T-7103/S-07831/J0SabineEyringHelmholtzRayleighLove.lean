import Mathlib.Tactic

/-!
# Sabine Reverberation, Eyring Equation, Helmholtz Resonator, Rayleigh and Love Waves

Five architectural-acoustics and elastodynamics/seismology theorems:
1. Sabine reverberation time c * V / A decreases strictly as total absorption A increases.
2. Eyring mean free path ratio V / S is strictly positive for positive volume and surface area.
3. Helmholtz resonator squared frequency c^2 * A / (V * L) grows strictly with neck area A.
4. Rayleigh surface wave speed ratio r * cs satisfies 0 < r * cs < cs when 0 < r < 1.
5. Love wave trapped-mode speed lies strictly between shear speeds cs1 < c < cs2.
-/

namespace J0SabineEyringHelmholtzRayleighLove

/-- Sabine reverberation time c * V / A decreases strictly with total absorption area A. -/
theorem sabine_absorption_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c V A1 A2 : K) (hc : 0 < c) (hV : 0 < V) (hA1 : 0 < A1) (hlt : A1 < A2) :
    c * V / A2 < c * V / A1 :=
  div_lt_div_of_pos_left (mul_pos hc hV) hA1 hlt

/-- Eyring room volume-to-surface factor V / S is strictly positive and linear in V. -/
theorem eyring_vs_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V1 V2 S : K) (hV1 : 0 < V1) (hS : 0 < S) :
    0 < V1 / S ∧ (V1 + V2) / S = V1 / S + V2 / S :=
  ⟨div_pos hV1 hS, add_div V1 V2 S⟩

/-- Helmholtz squared angular frequency c^2 * A / (V * L) grows strictly with port area A. -/
theorem helmholtz_area_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c A1 A2 V L : K) (hc : 0 < c) (hA : A1 < A2) (hV : 0 < V) (hL : 0 < L) :
    c ^ 2 * A1 / (V * L) < c ^ 2 * A2 / (V * L) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hA (pow_pos hc 2)) (mul_pos hV hL)

/-- Rayleigh surface-wave speed r * cs lies in (0, cs) for ratio r in (0, 1) and cs > 0. -/
theorem rayleigh_wave_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r cs : K) (hr0 : 0 < r) (hr1 : r < 1) (hcs : 0 < cs) :
    0 < r * cs ∧ r * cs < cs :=
  ⟨mul_pos hr0 hcs, by nlinarith⟩

/-- Love wave trapped-mode bracket: if cs1 < cs2 then midpoint lies strictly between them. -/
theorem love_wave_bracket {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cs1 cs2 : K) (hlt : cs1 < cs2) :
    cs1 < (cs1 + cs2) / 2 ∧ (cs1 + cs2) / 2 < cs2 :=
  ⟨by linarith, by linarith⟩

end J0SabineEyringHelmholtzRayleighLove
