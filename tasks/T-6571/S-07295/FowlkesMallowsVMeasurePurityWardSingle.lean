import Mathlib.Tactic

/-!
# Fowlkes-Mallows, V-Measure, Purity, Ward Linkage, and Single Linkage

Five clustering-evaluation and hierarchical-clustering theorems:
1. Fowlkes-Mallows squared index symmetry and [0, 1] bounds.
2. V-measure harmonic mean bounds.
3. Cluster purity [0, 1] bounds.
4. Ward linkage factor symmetry, positivity, and min bound.
5. Linkage distance order chain.
-/

namespace FowlkesMallowsVMeasurePurityWardSingle

theorem fm_sq_range {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    p * r = r * p ∧ 0 ≤ p * r ∧ p * r ≤ 1 :=
  ⟨mul_comm p r, mul_nonneg hp0 hr0, by nlinarith⟩

theorem vmeasure_harmonic {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h c : K) (hh : 0 < h) (hc : 0 < c) :
    min h c ≤ (2 * h * c) / (h + c) ∧ (2 * h * c) / (h + c) ≤ max h c :=
  ⟨(le_div_iff₀ (by linarith)).mpr (by nlinarith [min_le_left h c, min_le_right h c]),
    (div_le_iff₀ (by linarith)).mpr (by nlinarith [le_max_left h c, le_max_right h c])⟩

theorem purity_range {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (m sz : ι → K) (hm0 : ∀ i ∈ s, 0 ≤ m i) (hms : ∀ i ∈ s, m i ≤ sz i)
    (hden : 0 < ∑ i ∈ s, sz i) :
    0 ≤ (∑ i ∈ s, m i) / (∑ i ∈ s, sz i) ∧ (∑ i ∈ s, m i) / (∑ i ∈ s, sz i) ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg hm0) hden.le, (div_le_one hden).mpr (Finset.sum_le_sum hms)⟩

theorem ward_factor_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    let f := (n1 * n2) / (n1 + n2)
    f = (n2 * n1) / (n2 + n1) ∧ 0 < f ∧ f ≤ min n1 n2 := by
  dsimp only
  have hd : 0 < n1 + n2 := by linarith
  exact ⟨by ring, div_pos (mul_pos h1 h2) hd,
    le_min ((div_le_iff₀ hd).mpr (by nlinarith)) ((div_le_iff₀ hd).mpr (by nlinarith))⟩

theorem linkage_chain {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d1 d2 : K) :
    min d1 d2 ≤ (d1 + d2) / 2 ∧ (d1 + d2) / 2 ≤ max d1 d2 :=
  ⟨by linarith [min_le_left d1 d2, min_le_right d1 d2],
    by linarith [le_max_left d1 d2, le_max_right d1 d2]⟩

end FowlkesMallowsVMeasurePurityWardSingle
