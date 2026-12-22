import Mathlib.Tactic

/-!
# Burgers Model, Zener Solid, Arruda-Boyce, Mooney-Rivlin, and Neo-Hookean

Five viscoelasticity and hyperelasticity theorems:
1. Burgers creep compliance J0 + t / eta0 + J1 * (1 - w) grows strictly with time t.
2. Zener standard linear solid instantaneous modulus E0 + E1 dominates equilibrium modulus E0.
3. Arruda-Boyce chain stretch energy factor mu * (I1 - 3) / 2 is nonnegative for I1 >= 3.
4. Mooney-Rivlin energy C10 * (I1 - 3) + C01 * (I2 - 3) is nonnegative for I1, I2 >= 3.
5. Neo-Hookean incompressible shear energy C10 * (I1 - 3) vanishes iff I1 = 3 (for C10 != 0).
-/

namespace J0BurgersZenerArrudaMooneyRivlinNeoHookean

/-- Burgers creep compliance J0 + t / eta0 + extra grows strictly with time t for eta0 > 0. -/
theorem burgers_creep_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (J0 ex eta0 t1 t2 : K) (heta : 0 < eta0) (hlt : t1 < t2) :
    J0 + t1 / eta0 + ex < J0 + t2 / eta0 + ex := by
  linarith [div_lt_div_of_pos_right hlt heta]

/-- Zener solid instantaneous modulus E0 + E1 strictly exceeds equilibrium modulus E0 when E1 > 0. -/
theorem zener_modulus_gt_eq {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (E0 E1 : K) (h1 : 0 < E1) : E0 < E0 + E1 := by
  linarith

/-- Arruda-Boyce leading energy density mu * (I1 - 3) / 2 is nonnegative when mu >= 0 and I1 >= 3. -/
theorem arruda_boyce_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu I1 : K) (hmu : 0 ≤ mu) (hI : 3 ≤ I1) :
    0 ≤ mu * (I1 - 3) / 2 :=
  div_nonneg (mul_nonneg hmu (by linarith)) (by norm_num)

/-- Mooney-Rivlin hyperelastic energy density is nonnegative when C10, C01 >= 0 and I1, I2 >= 3. -/
theorem mooney_rivlin_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C10 C01 I1 I2 : K) (hc1 : 0 ≤ C10) (hc2 : 0 ≤ C01) (hI1 : 3 ≤ I1) (hI2 : 3 ≤ I2) :
    0 ≤ C10 * (I1 - 3) + C01 * (I2 - 3) :=
  add_nonneg (mul_nonneg hc1 (by linarith)) (mul_nonneg hc2 (by linarith))

/-- Neo-Hookean energy density C10 * (I1 - 3) vanishes iff I1 = 3 when C10 != 0. -/
theorem neo_hookean_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    (C10 I1 : K) (hC : C10 ≠ 0) :
    C10 * (I1 - 3) = 0 ↔ I1 = 3 := by
  rw [mul_eq_zero, or_iff_right hC, sub_eq_zero]

end J0BurgersZenerArrudaMooneyRivlinNeoHookean
