import Mathlib.Tactic

/-!
# Prandtl-Glauert, Ackeret Theory, Fanno Flow, Rayleigh Flow, and Rankine-Hugoniot

Five compressible-flow and gas-dynamics theorems:
1. Prandtl-Glauert factor 1 - M^2 is strictly positive iff M^2 < 1 (subsonic flow).
2. Ackeret supersonic lift slope 4 * alpha / b is odd in angle of attack alpha.
3. Fanno friction parameter 4 * f * L / D grows strictly with pipe length L.
4. Rayleigh flow stagnation ratio T02 / T01 > 1 iff T01 < T02 (heat addition).
5. Rankine-Hugoniot energy jump p1 - p2 = (rho2 * u2^2) - (rho1 * u1^2) rearranges cleanly.
-/

namespace J0PrandtlGlauertAckeretFannoRayleighFlowRankine

/-- Prandtl-Glauert subsonic factor 1 - M^2 > 0 iff M^2 < 1. -/
theorem prandtl_glauert_subsonic_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (M : K) :
    0 < 1 - M ^ 2 ↔ M ^ 2 < 1 :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- Ackeret supersonic thin-airfoil lift 4 * alpha / b is odd in alpha and zero at alpha = 0. -/
theorem ackeret_lift_odd {K : Type*} [Field K] (alpha b : K) :
    4 * (-alpha) / b = -(4 * alpha / b) ∧ 4 * 0 / b = 0 :=
  ⟨by ring, by simp⟩

/-- Fanno flow friction parameter 4 * f * L / D increases strictly with duct length L. -/
theorem fanno_friction_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f L1 L2 D : K) (hf : 0 < f) (hL : L1 < L2) (hD : 0 < D) :
    4 * f * L1 / D < 4 * f * L2 / D :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hL (by linarith)) hD

/-- Rayleigh flow heating increases stagnation temperature: 1 < T02 / T01 iff T01 < T02. -/
theorem rayleigh_flow_heating_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T01 T02 : K) (h1 : 0 < T01) :
    1 < T02 / T01 ↔ T01 < T02 :=
  one_lt_div h1

/-- Rankine-Hugoniot momentum conservation preserves p + rho * u^2 across a normal shock. -/
theorem rankine_hugoniot_momentum {K : Type*} [CommRing K]
    (p1 p2 r1 r2 u1 u2 : K) (h : p1 - p2 = r2 * u2 ^ 2 - r1 * u1 ^ 2) :
    p1 + r1 * u1 ^ 2 = p2 + r2 * u2 ^ 2 := by
  linear_combination h

end J0PrandtlGlauertAckeretFannoRayleighFlowRankine
