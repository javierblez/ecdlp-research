import Mathlib.Tactic

/-!
# Child-Langmuir, Paschen Law, Townsend, Saha-Langmuir, and Richardson-Dushman

Five vacuum-electronics, gas-discharge, and thermionic-emission theorems:
1. Child-Langmuir spacing antitonicity.
2. Paschen p*d monotonicity.
3. Townsend exponent nonnegativity iff.
4. Saha-Langmuir yield bounds.
5. Richardson-Dushman flux monotonicity.
-/

namespace ChildLangmuirPaschenTownsendSahaRichardson

theorem cl_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k v32 d1 d2 : K) (hk : 0 < k) (hv : 0 < v32) (hd1 : 0 < d1) (hlt : d1 < d2) :
    k * v32 / d2 ^ 2 < k * v32 / d1 ^ 2 :=
  div_lt_div_of_pos_left (mul_pos hk hv) (sq_pos_of_ne_zero hd1.ne') (by nlinarith)

theorem paschen_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p d1 d2 : K) (hp : 0 < p) (hlt : d1 < d2) : p * d1 < p * d2 :=
  mul_lt_mul_of_pos_left hlt hp

theorem townsend_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha d : K) (hd : 0 < d) : 0 ≤ alpha * d ↔ 0 ≤ alpha :=
  ⟨fun h => by nlinarith, fun h => mul_nonneg h hd.le⟩

theorem sl_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) (ha : 0 < a) : 0 < a / (1 + a) ∧ a / (1 + a) < 1 :=
  ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem rd_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (A b T1 T2 : K) (hA : 0 < A) (hb : 0 < b) (hT1 : 0 ≤ T1) (hlt : T1 < T2) :
    A * T1 ^ 2 * b < A * T2 ^ 2 * b :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) hA) hb

end ChildLangmuirPaschenTownsendSahaRichardson
