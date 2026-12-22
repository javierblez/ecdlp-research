import Mathlib.Tactic

/-!
# Palmgren-Miner Rule, Larson-Miller, Norton Creep, Coble Creep, and Lever Rule

Five fatigue-accumulation, high-temperature-creep, and phase-diagram theorems:
1. Palmgren-Miner cumulative damage nonnegativity.
2. Larson-Miller parameter temperature monotonicity.
3. Norton power-law creep stress monotonicity.
4. Coble creep grain-size antitonicity.
5. Binary Lever rule phase-fraction normalization and nonnegativity.
-/

namespace PalmgrenMinerLarsonMillerNortonCobleLeverRule

theorem pm_nonneg {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (n N : ι → K) (hn : ∀ i ∈ s, 0 ≤ n i) (hN : ∀ i ∈ s, 0 < N i) :
    0 ≤ ∑ i ∈ s, n i / N i :=
  Finset.sum_nonneg fun i hi => div_nonneg (hn i hi) (hN i hi).le

theorem lm_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (T1 T2 p : K) (hlt : T1 < T2) (hp : 0 < p) : T1 * p < T2 * p :=
  mul_lt_mul_of_pos_right hlt hp

theorem norton_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (A s1 s2 : K) (n : ℕ) (hA : 0 < A) (hs1 : 0 ≤ s1) (hlt : s1 < s2) (hn : n ≠ 0) :
    A * s1 ^ n < A * s2 ^ n :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hs1 hn) hA

theorem coble_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c d1 d2 : K) (hc : 0 < c) (hd1 : 0 < d1) (hlt : d1 < d2) :
    c / d2 ^ 3 < c / d1 ^ 3 :=
  div_lt_div_of_pos_left hc (pow_pos hd1 3) (pow_lt_pow_left₀ hlt hd1.le (by norm_num))

theorem lever_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cL c0 cS : K) (h1 : cL ≤ c0) (h2 : c0 ≤ cS) (hlt : cL < cS) :
    (c0 - cL) / (cS - cL) + (cS - c0) / (cS - cL) = 1 ∧
      0 ≤ (c0 - cL) / (cS - cL) ∧ 0 ≤ (cS - c0) / (cS - cL) := by
  have hd : 0 < cS - cL := by linarith
  refine ⟨?_, div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le⟩
  field_simp [hd.ne']
  ring

end PalmgrenMinerLarsonMillerNortonCobleLeverRule
