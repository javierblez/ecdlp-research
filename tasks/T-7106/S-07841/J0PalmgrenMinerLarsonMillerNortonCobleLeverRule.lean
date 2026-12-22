import Mathlib.Tactic

/-!
# Palmgren-Miner Rule, Larson-Miller, Norton Creep, Coble Creep, and Lever Rule

Five fatigue-accumulation, high-temperature-creep, and phase-diagram theorems:
1. Palmgren-Miner cumulative damage sum n_i / N_i is nonnegative and additive over blocks.
2. Larson-Miller parameter T * (C + logt) grows strictly with temperature T for C + logt > 0.
3. Norton creep rate A * sig^n strictly grows with applied stress sig >= 0 for n != 0.
4. Coble grain-boundary creep rate c / d^3 strictly decreases as grain diameter d grows.
5. Binary Lever rule fractions (c0 - cL)/(cS - cL) and (cS - c0)/(cS - cL) sum to 1 in [0, 1].
-/

namespace J0PalmgrenMinerLarsonMillerNortonCobleLeverRule

/-- Palmgren-Miner cumulative damage over load blocks is nonnegative when n_i >= 0 and N_i > 0. -/
theorem palmgren_miner_nonneg {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (n N : ι → K) (hn : ∀ i ∈ s, 0 ≤ n i) (hN : ∀ i ∈ s, 0 < N i) :
    0 ≤ ∑ i ∈ s, n i / N i :=
  Finset.sum_nonneg fun i hi => div_nonneg (hn i hi) (hN i hi).le

/-- Larson-Miller creep parameter T * p increases strictly with temperature T when p > 0. -/
theorem larson_miller_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (T1 T2 p : K) (hlt : T1 < T2) (hp : 0 < p) :
    T1 * p < T2 * p :=
  mul_lt_mul_of_pos_right hlt hp

/-- Norton power-law creep rate A * sig^n grows strictly with stress sig >= 0 for n != 0. -/
theorem norton_creep_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (A s1 s2 : K) (n : ℕ) (hA : 0 < A) (hs1 : 0 ≤ s1) (hlt : s1 < s2) (hn : n ≠ 0) :
    A * s1 ^ n < A * s2 ^ n :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hs1 hn) hA

/-- Coble creep rate c / d^3 decreases strictly as grain size d increases. -/
theorem coble_creep_grain_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c d1 d2 : K) (hc : 0 < c) (hd1 : 0 < d1) (hlt : d1 < d2) :
    c / d2 ^ 3 < c / d1 ^ 3 :=
  div_lt_div_of_pos_left hc (pow_pos hd1 3) (pow_lt_pow_left₀ hlt hd1.le (by norm_num))

/-- Binary Lever rule phase fractions sum to 1 and lie in [0, 1] when cL <= c0 <= cS and cL < cS. -/
theorem lever_rule_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cL c0 cS : K) (h1 : cL ≤ c0) (h2 : c0 ≤ cS) (hlt : cL < cS) :
    let fS := (c0 - cL) / (cS - cL)
    let fL := (cS - c0) / (cS - cL)
    fS + fL = 1 ∧ 0 ≤ fS ∧ 0 ≤ fL := by
  dsimp only
  have hd : 0 < cS - cL := by linarith
  refine ⟨?_, div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le⟩
  field_simp [hd.ne']
  ring

end J0PalmgrenMinerLarsonMillerNortonCobleLeverRule
