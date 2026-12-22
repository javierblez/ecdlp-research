import Mathlib.Tactic

/-!
# Fourier Heat Law, Manning Equation, Chezy Law, Blasius Drag, and Hertz Contact

Five heat-transfer, hydraulics, boundary-layer, and contact-mechanics theorems:
1. Fourier heat flux down-gradient positivity iff.
2. Manning velocity slope monotonicity.
3. Chezy squared velocity linearity in slope.
4. Blasius squared drag coefficient antitonicity in Reynolds number.
5. Hertz contact stiffness modulus monotonicity.
-/

namespace FourierHeatManningChezyBlasiusHertz

theorem fourier_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k T1 T2 L : K) (hk : 0 < k) (hL : 0 < L) :
    0 < k * (T1 - T2) / L ↔ T2 < T1 :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (k * (T1 - T2)) hL.ne'],
   fun h => div_pos (mul_pos hk (by linarith)) hL⟩

theorem manning_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k S1 S2 n : K) (hk : 0 < k) (hS : S1 < S2) (hn : 0 < n) :
    k * S1 / n < k * S2 / n :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hS hk) hn

theorem chezy_linear {K : Type*} [CommRing K] (C R S1 S2 : K) :
    C ^ 2 * R * (S1 + S2) = C ^ 2 * R * S1 + C ^ 2 * R * S2 ∧ C ^ 2 * R * 0 = 0 :=
  ⟨by ring, by ring⟩

theorem blasius_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c Re1 Re2 : K) (hc : 0 < c) (h1 : 0 < Re1) (hlt : Re1 < Re2) :
    c ^ 2 / Re2 < c ^ 2 / Re1 :=
  div_lt_div_of_pos_left (pow_pos hc 2) h1 hlt

theorem hertz_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E1 E2 a : K) (hlt : E1 < E2) (ha : 0 < a) :
    (4 / 3 : K) * E1 * a < (4 / 3 : K) * E2 * a :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (by norm_num)) ha

end FourierHeatManningChezyBlasiusHertz
