import Mathlib.Tactic

/-!
# K-Means, Local Outlier Factor, Mean Shift, BIRCH, and Dendrogram Ultrametric

Five clustering and anomaly-detection theorems:
1. K-means centroid mean mu minimizes sum of squared errors sum (x_i - c)^2.
2. Local Outlier Factor ratio lrd_avg / lrd_p equals 1 iff local density matches neighbors.
3. Mean shift weighted average stays inside the convex hull [min, max] of samples.
4. BIRCH clustering feature additivity: (N1+N2, LS1+LS2, SS1+SS2) preserves centroid identity.
5. Dendrogram ultrametric strong triangle inequality implies ordinary triangle inequality.
-/

namespace J0KMeansLOFMeanShiftBIRCHDendrogram

/-- K-means bias-variance identity: sum (x - c)^2 = sum (x - mu)^2 + |s| * (mu - c)^2. -/
theorem kmeans_centroid_optimal {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (x : ι → K) (mu c : K)
    (hmean : ∑ i ∈ s, (x i - mu) = 0) :
    ∑ i ∈ s, (x i - mu) ^ 2 ≤ ∑ i ∈ s, (x i - c) ^ 2 := by
  have hexp : ∀ i, (x i - c) ^ 2 = (x i - mu) ^ 2 + 2 * (mu - c) * (x i - mu) + (mu - c) ^ 2 :=
    fun i => by ring
  have hsum : ∑ i ∈ s, (x i - c) ^ 2 =
      ∑ i ∈ s, (x i - mu) ^ 2 + (s.card : K) * (mu - c) ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  linarith [mul_nonneg (Nat.cast_nonneg (α := K) s.card) (sq_nonneg (mu - c))]

/-- Local Outlier Factor ratio avg_lrd / lrd_p is nonnegative and >= 1 iff point is sparser. -/
theorem lof_ratio_threshold {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (avgLrd lrd : K) (ha : 0 ≤ avgLrd) (hl : 0 < lrd) :
    0 ≤ avgLrd / lrd ∧ (1 < avgLrd / lrd ↔ lrd < avgLrd) ∧ (avgLrd / lrd = 1 ↔ avgLrd = lrd) :=
  ⟨div_nonneg ha hl.le, one_lt_div hl, div_eq_one_iff_eq hl.ne'⟩

/-- Mean shift kernel-weighted average stays inside [lo, hi] when all points lie in [lo, hi]. -/
theorem mean_shift_convex_hull {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w x : ι → K) (lo hi : K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hlo : ∀ i ∈ s, lo ≤ x i) (hhi : ∀ i ∈ s, x i ≤ hi)
    (hden : 0 < ∑ i ∈ s, w i) :
    let m := (∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i)
    lo ≤ m ∧ m ≤ hi := by
  dsimp only
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · calc lo * ∑ i ∈ s, w i = ∑ i ∈ s, w i * lo := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i ∈ s, w i * x i := Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hlo i hi') (hw i hi'))
  · calc ∑ i ∈ s, w i * x i ≤ ∑ i ∈ s, w i * hi := Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hhi i hi') (hw i hi'))
      _ = hi * ∑ i ∈ s, w i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

/-- BIRCH clustering feature additivity preserves pooled variance identity SS - LS^2 / N. -/
theorem birch_cf_additivity {K : Type*} [Field K]
    (n1 n2 ls1 ls2 ss1 ss2 : K) (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) (h12 : n1 + n2 ≠ 0) :
    (ss1 + ss2) - (ls1 + ls2) ^ 2 / (n1 + n2) =
      (ss1 - ls1 ^ 2 / n1) + (ss2 - ls2 ^ 2 / n2) +
        (n1 * n2 / (n1 + n2)) * (ls1 / n1 - ls2 / n2) ^ 2 := by
  field_simp [h1, h2, h12]
  ring

/-- Ultrametric inequality d(x, z) <= max(d(x, y), d(y, z)) implies triangle inequality. -/
theorem dendrogram_ultrametric_triangle {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (dxy dyz dxz : K)
    (hxy : 0 ≤ dxy) (hyz : 0 ≤ dyz) (hultra : dxz ≤ max dxy dyz) :
    dxz ≤ dxy + dyz :=
  le_trans hultra (max_le (by linarith) (by linarith))

end J0KMeansLOFMeanShiftBIRCHDendrogram
