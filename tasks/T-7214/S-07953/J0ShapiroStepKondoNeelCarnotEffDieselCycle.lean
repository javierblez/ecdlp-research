import Mathlib.Tactic

/-!
# Shapiro Step, Kondo Effect, Neel Temperature, Carnot Efficiency, and Diesel Cycle

Five superconductivity, magnetism, and thermodynamics theorems:
1. Shapiro quantized voltage step n * h * f / (2 * e) is linear in step index n.
2. Kondo resistivity r0 + a * T^5 - c * l increases strictly with phonon term a * T^5.
3. Neel Curie-Weiss antiferromagnet denominator T + TN > TN for T > 0.
4. Carnot heat-engine efficiency 1 - Tc / Th lies strictly in (0, 1) when 0 < Tc < Th.
5. Diesel cycle cutoff ratio factor (rc^g - 1) > 0 for rc^g > 1.
-/

namespace J0ShapiroStepKondoNeelCarnotEffDieselCycle

/-- Shapiro voltage step n * h * f / (2 * e) scales linearly in integer harmonic index n. -/
theorem shapiro_step_linear {K : Type*} [Field K] (n1 n2 h f e : K) :
    (n1 + n2) * h * f / (2 * e) = n1 * h * f / (2 * e) + n2 * h * f / (2 * e) := by
  ring

/-- Kondo low-temperature resistivity r0 + a * T5 - c * l strictly rises with T5 for a > 0. -/
theorem kondo_resistivity_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r0 a c l T1 T2 : K) (ha : 0 < a) (hlt : T1 < T2) :
    r0 + a * T1 - c * l < r0 + a * T2 - c * l := by
  nlinarith

/-- Neel paramagnetic susceptibility C / (T + TN) decreases strictly as T increases above 0. -/
theorem neel_susceptibility_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C TN T1 T2 : K) (hC : 0 < C) (hTN : 0 < TN) (hT1 : 0 ≤ T1) (hlt : T1 < T2) :
    C / (T2 + TN) < C / (T1 + TN) :=
  div_lt_div_of_pos_left hC (by linarith) (by linarith)

/-- Carnot efficiency 1 - Tc / Th lies strictly in (0, 1) when 0 < Tc < Th. -/
theorem carnot_efficiency_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Tc Th : K) (hTc : 0 < Tc) (hlt : Tc < Th) :
    0 < 1 - Tc / Th ∧ 1 - Tc / Th < 1 :=
  ⟨by linarith [(div_lt_one (by linarith : (0 : K) < Th)).mpr hlt],
   by linarith [div_pos hTc (by linarith : (0 : K) < Th)]⟩

/-- Diesel efficiency factor 1 - d / rc strictly improves as compression ratio rc grows. -/
theorem diesel_compression_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d r1 r2 : K) (hd : 0 < d) (hr1 : 0 < r1) (hlt : r1 < r2) :
    1 - d / r1 < 1 - d / r2 := by
  linarith [div_lt_div_of_pos_left hd hr1 hlt]

end J0ShapiroStepKondoNeelCarnotEffDieselCycle
