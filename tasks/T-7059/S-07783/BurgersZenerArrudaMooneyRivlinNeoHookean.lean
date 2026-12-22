import Mathlib.Tactic

/-!
# Burgers Model, Zener Solid, Arruda-Boyce, Mooney-Rivlin, and Neo-Hookean

Five viscoelasticity and hyperelasticity theorems:
1. Burgers creep compliance monotonicity.
2. Zener solid instantaneous vs equilibrium modulus.
3. Arruda-Boyce leading energy nonnegativity.
4. Mooney-Rivlin hyperelastic energy nonnegativity.
5. Neo-Hookean energy zero iff undeformed.
-/

namespace BurgersZenerArrudaMooneyRivlinNeoHookean

theorem burgers_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (J0 ex eta0 t1 t2 : K) (heta : 0 < eta0) (hlt : t1 < t2) :
    J0 + t1 / eta0 + ex < J0 + t2 / eta0 + ex := by
  linarith [div_lt_div_of_pos_right hlt heta]

theorem zener_gt {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (E0 E1 : K) (h1 : 0 < E1) : E0 < E0 + E1 := by
  linarith

theorem arruda_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu I1 : K) (hmu : 0 ≤ mu) (hI : 3 ≤ I1) : 0 ≤ mu * (I1 - 3) / 2 :=
  div_nonneg (mul_nonneg hmu (by linarith)) (by norm_num)

theorem mooney_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (C10 C01 I1 I2 : K) (hc1 : 0 ≤ C10) (hc2 : 0 ≤ C01) (hI1 : 3 ≤ I1) (hI2 : 3 ≤ I2) :
    0 ≤ C10 * (I1 - 3) + C01 * (I2 - 3) :=
  add_nonneg (mul_nonneg hc1 (by linarith)) (mul_nonneg hc2 (by linarith))

theorem neo_hookean_iff {K : Type*} [CommRing K] [IsDomain K]
    (C10 I1 : K) (hC : C10 ≠ 0) : C10 * (I1 - 3) = 0 ↔ I1 = 3 := by
  rw [mul_eq_zero, or_iff_right hC, sub_eq_zero]

end BurgersZenerArrudaMooneyRivlinNeoHookean
