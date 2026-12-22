import Mathlib.Tactic

/-!
# Fourier Heat Law, Manning Equation, Chezy Law, Blasius Drag, and Hertz Contact

Five heat-transfer, hydraulics, boundary-layer, and contact-mechanics theorems:
1. Fourier heat conduction flux k * (T1 - T2) / L is strictly positive iff T2 < T1.
2. Manning open-channel velocity scaling factor R_h / n grows strictly with hydraulic radius.
3. Chezy velocity squared C^2 * R * S scales linearly in bed slope S.
4. Blasius laminar skin friction 1.328 / Re^1/2 satisfies squared form c^2 / Re strictly decreasing.
5. Hertz contact pressure scales strictly with effective modulus E* for fixed load and radius.
-/

namespace J0FourierHeatManningChezyBlasiusHertz

/-- Fourier heat conduction flux k * (T1 - T2) / L flows strictly hot-to-cold iff T2 < T1. -/
theorem fourier_heat_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k T1 T2 L : K) (hk : 0 < k) (hL : 0 < L) :
    0 < k * (T1 - T2) / L ↔ T2 < T1 :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (k * (T1 - T2)) hL.ne'],
   fun h => div_pos (mul_pos hk (by linarith)) hL⟩

/-- Manning velocity ratio k * S / n strictly grows with channel slope factor S. -/
theorem manning_slope_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k S1 S2 n : K) (hk : 0 < k) (hS : S1 < S2) (hn : 0 < n) :
    k * S1 / n < k * S2 / n :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hS hk) hn

/-- Chezy squared velocity C^2 * R * S is linear in hydraulic slope S and vanishes when S = 0. -/
theorem chezy_sq_linear {K : Type*} [CommRing K] (C R S1 S2 : K) :
    C ^ 2 * R * (S1 + S2) = C ^ 2 * R * S1 + C ^ 2 * R * S2 ∧ C ^ 2 * R * 0 = 0 :=
  ⟨by ring, by ring⟩

/-- Blasius squared drag coefficient c^2 / Re decreases strictly as Reynolds number increases. -/
theorem blasius_sq_antitone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c Re1 Re2 : K) (hc : 0 < c) (h1 : 0 < Re1) (hlt : Re1 < Re2) :
    c ^ 2 / Re2 < c ^ 2 / Re1 :=
  div_lt_div_of_pos_left (pow_pos hc 2) h1 hlt

/-- Hertz contact stiffness ratio (4/3) * E* * a strictly grows with effective modulus E*. -/
theorem hertz_stiffness_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E1 E2 a : K) (hlt : E1 < E2) (ha : 0 < a) :
    (4 / 3 : K) * E1 * a < (4 / 3 : K) * E2 * a := by
  have h1 : (4 / 3 : K) * E1 < (4 / 3 : K) * E2 :=
    mul_lt_mul_of_pos_left hlt (by norm_num)
  exact mul_lt_mul_of_pos_right h1 ha

end J0FourierHeatManningChezyBlasiusHertz
