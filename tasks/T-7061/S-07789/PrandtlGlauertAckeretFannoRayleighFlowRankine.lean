import Mathlib.Tactic

/-!
# Prandtl-Glauert, Ackeret Theory, Fanno Flow, Rayleigh Flow, and Rankine-Hugoniot

Five compressible-flow and gas-dynamics theorems:
1. Prandtl-Glauert subsonic positivity iff.
2. Ackeret supersonic lift odd symmetry.
3. Fanno friction parameter monotonicity.
4. Rayleigh flow heating threshold iff.
5. Rankine-Hugoniot momentum flux conservation.
-/

namespace PrandtlGlauertAckeretFannoRayleighFlowRankine

theorem pg_subsonic_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (M : K) : 0 < 1 - M ^ 2 ↔ M ^ 2 < 1 :=
  ⟨fun h => by linarith, fun h => by linarith⟩

theorem ackeret_odd {K : Type*} [Field K] (alpha b : K) :
    4 * (-alpha) / b = -(4 * alpha / b) ∧ 4 * 0 / b = 0 :=
  ⟨by ring, by simp⟩

theorem fanno_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f L1 L2 D : K) (hf : 0 < f) (hL : L1 < L2) (hD : 0 < D) :
    4 * f * L1 / D < 4 * f * L2 / D :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hL (by linarith)) hD

theorem rayleigh_heating_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T01 T02 : K) (h1 : 0 < T01) : 1 < T02 / T01 ↔ T01 < T02 :=
  one_lt_div h1

theorem rh_momentum {K : Type*} [CommRing K]
    (p1 p2 r1 r2 u1 u2 : K) (h : p1 - p2 = r2 * u2 ^ 2 - r1 * u1 ^ 2) :
    p1 + r1 * u1 ^ 2 = p2 + r2 * u2 ^ 2 := by
  linear_combination h

end PrandtlGlauertAckeretFannoRayleighFlowRankine
