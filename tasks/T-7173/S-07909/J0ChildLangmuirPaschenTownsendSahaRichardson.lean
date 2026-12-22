import Mathlib.Tactic

/-!
# Child-Langmuir, Paschen Law, Townsend, Saha-Langmuir, and Richardson-Dushman

Five vacuum-electronics, gas-discharge, and thermionic-emission theorems:
1. Child-Langmuir space-charge current k * V32 / d^2 decreases strictly as gap d grows.
2. Paschen breakdown product p * d is symmetric and strictly monotone in gap d.
3. Townsend avalanche multiplication factor alpha * d >= 0 iff alpha >= 0 for d > 0.
4. Saha-Langmuir surface ionization ratio a / (1 + a) lies strictly in (0, 1) for a > 0.
5. Richardson-Dushman thermionic flux A * T^2 * b grows strictly with temperature T >= 0.
-/

namespace J0ChildLangmuirPaschenTownsendSahaRichardson

/-- Child-Langmuir diode current k * v32 / d^2 strictly decreases with plate spacing d. -/
theorem child_langmuir_spacing_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k v32 d1 d2 : K) (hk : 0 < k) (hv : 0 < v32) (hd1 : 0 < d1) (hlt : d1 < d2) :
    k * v32 / d2 ^ 2 < k * v32 / d1 ^ 2 :=
  div_lt_div_of_pos_left (mul_pos hk hv) (sq_pos_of_ne_zero hd1.ne') (by nlinarith)

/-- Paschen similarity variable p * d grows strictly with spacing d for pressure p > 0. -/
theorem paschen_pd_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p d1 d2 : K) (hp : 0 < p) (hlt : d1 < d2) :
    p * d1 < p * d2 :=
  mul_lt_mul_of_pos_left hlt hp

/-- Townsend exponent alpha * d >= 0 iff ionization coeff alpha >= 0 when gap d > 0. -/
theorem townsend_nonneg_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha d : K) (hd : 0 < d) :
    0 ≤ alpha * d ↔ 0 ≤ alpha :=
  ⟨fun h => by nlinarith, fun h => mul_nonneg h hd.le⟩

/-- Saha-Langmuir ion yield fraction a / (1 + a) lies strictly in (0, 1) for ratio a > 0. -/
theorem saha_langmuir_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) (ha : 0 < a) :
    0 < a / (1 + a) ∧ a / (1 + a) < 1 :=
  ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Richardson-Dushman emission flux A * T^2 * b grows strictly with temperature T >= 0. -/
theorem richardson_dushman_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (A b T1 T2 : K) (hA : 0 < A) (hb : 0 < b) (hT1 : 0 ≤ T1) (hlt : T1 < T2) :
    A * T1 ^ 2 * b < A * T2 ^ 2 * b :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) hA) hb

end J0ChildLangmuirPaschenTownsendSahaRichardson
