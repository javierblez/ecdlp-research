import Mathlib.Tactic

/-!
# Fowlkes-Mallows, V-Measure, Purity, Ward Linkage, and Single Linkage

Five clustering-evaluation and hierarchical-clustering theorems:
1. Fowlkes-Mallows squared index prec * rec lies in [0, 1] and is symmetric.
2. V-measure harmonic mean 2 * h * c / (h + c) lies in [min h c, max h c].
3. Cluster purity (sum max_c) / n lies in [0, 1] when each max_c <= cluster size.
4. Ward linkage Lance-Williams factor n_i * n_j / (n_i + n_j) is symmetric and positive.
5. Single linkage ultrametric step min(d1, d2) <= average (d1 + d2) / 2 <= max(d1, d2).
-/

namespace J0FowlkesMallowsVMeasurePurityWardSingle

/-- Fowlkes-Mallows squared index prec * rec is symmetric and lies in [0, 1]. -/
theorem fowlkes_mallows_sq_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    p * r = r * p ∧ 0 ≤ p * r ∧ p * r ≤ 1 :=
  ⟨mul_comm p r, mul_nonneg hp0 hr0, by nlinarith⟩

/-- V-measure harmonic mean 2*h*c / (h + c) lies between min h c and max h c. -/
theorem v_measure_harmonic_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h c : K) (hh : 0 < h) (hc : 0 < c) :
    let v := (2 * h * c) / (h + c)
    min h c ≤ v ∧ v ≤ max h c := by
  dsimp only
  have hd : 0 < h + c := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith [min_le_left h c, min_le_right h c]),
    (div_le_iff₀ hd).mpr (by nlinarith [le_max_left h c, le_max_right h c])⟩

/-- Cluster purity ratio (sum m_i) / (sum s_i) lies in [0, 1] when 0 <= m_i <= s_i. -/
theorem purity_bounds {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (m sz : ι → K) (hm0 : ∀ i ∈ s, 0 ≤ m i) (hms : ∀ i ∈ s, m i ≤ sz i)
    (hden : 0 < ∑ i ∈ s, sz i) :
    0 ≤ (∑ i ∈ s, m i) / (∑ i ∈ s, sz i) ∧ (∑ i ∈ s, m i) / (∑ i ∈ s, sz i) ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg hm0) hden.le, (div_le_one hden).mpr (Finset.sum_le_sum hms)⟩

/-- Ward linkage factor (n1 * n2) / (n1 + n2) is symmetric, positive, and <= min n1 n2. -/
theorem ward_linkage_factor_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    let f := (n1 * n2) / (n1 + n2)
    f = (n2 * n1) / (n2 + n1) ∧ 0 < f ∧ f ≤ min n1 n2 := by
  dsimp only
  have hd : 0 < n1 + n2 := by linarith
  refine ⟨by ring, div_pos (mul_pos h1 h2) hd, le_min ?_ ?_⟩
  · exact (div_le_iff₀ hd).mpr (by nlinarith)
  · exact (div_le_iff₀ hd).mpr (by nlinarith)

/-- Single linkage <= average linkage <= complete linkage for any two inter-cluster distances. -/
theorem linkage_order_chain {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d1 d2 : K) :
    min d1 d2 ≤ (d1 + d2) / 2 ∧ (d1 + d2) / 2 ≤ max d1 d2 :=
  ⟨by linarith [min_le_left d1 d2, min_le_right d1 d2],
    by linarith [le_max_left d1 d2, le_max_right d1 d2]⟩

end J0FowlkesMallowsVMeasurePurityWardSingle
