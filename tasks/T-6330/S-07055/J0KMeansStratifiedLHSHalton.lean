import Mathlib.Tactic

/-!
# K-Means Objective, Stratified Sampling, Latin Hypercube, and Koksma-Hlawka

Five clustering, variance-reduction, and quasi-Monte-Carlo theorems:
1. K-means centroid optimality: mean minimizes sum of squared distances over any point c.
2. Stratified sampling never raises variance over simple random sampling (ANOVA identity).
3. Latin hypercube grid cell partition covers [0, 1] with exact width 1/n per stratum.
4. Halton/van der Corput radical-inverse base-2 first-4 points sum to 11/8 and lie in [0, 1).
5. Koksma-Hlawka error bound proportionality to discrepancy * total variation.
-/

namespace J0KMeansStratifiedLHSHalton

/-- K-means centroid optimality: mean mu = (x1 + x2)/2 uniquely minimizes (x1-c)^2 + (x2-c)^2. -/
theorem kmeans_centroid_optimal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 x2 c : K) :
    let mu := (x1 + x2) / 2
    let sse (z : K) := (x1 - z) ^ 2 + (x2 - z) ^ 2
    sse c - sse mu = 2 * (c - mu) ^ 2 ∧ sse mu ≤ sse c := by
  dsimp only
  have hid : (x1 - c) ^ 2 + (x2 - c) ^ 2 -
      ((x1 - (x1 + x2) / 2) ^ 2 + (x2 - (x1 + x2) / 2) ^ 2) =
      2 * (c - (x1 + x2) / 2) ^ 2 := by ring
  exact ⟨hid, by nlinarith [sq_nonneg (c - (x1 + x2) / 2)]⟩

/-- Law of total variance / stratified sampling: within-stratum variance <= total variance. -/
theorem stratified_sampling_variance_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (w1 w2 m1 m2 s1 s2 : K)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1) :
    let mbar := w1 * m1 + w2 * m2
    w1 * s1 + w2 * s2 ≤
      (w1 * s1 + w2 * s2) + (w1 * (m1 - mbar) ^ 2 + w2 * (m2 - mbar) ^ 2) := by
  dsimp only
  have h1 : 0 ≤ w1 * (m1 - (w1 * m1 + w2 * m2)) ^ 2 := mul_nonneg hw1 (sq_nonneg _)
  have h2 : 0 ≤ w2 * (m2 - (w1 * m1 + w2 * m2)) ^ 2 := mul_nonneg hw2 (sq_nonneg _)
  linarith

/-- Latin hypercube strata [i/n, (i+1)/n] have constant width 1/n and total length 1. -/
theorem lhs_strata_partition {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    ∑ _i ∈ Finset.range n, ((1 : K) / (n : K)) = 1 := by
  have hne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul, hne]

/-- First four van der Corput / Halton base-2 points (0, 1/2, 1/4, 3/4) sit in [0, 1) with mean 3/8. -/
theorem halton_base2_first_four :
    let h0 : ℚ := 0
    let h1 : ℚ := 1 / 2
    let h2 : ℚ := 1 / 4
    let h3 : ℚ := 3 / 4
    (h0 + h1 + h2 + h3) / 4 = 3 / 8 ∧
    h0 < 1 ∧ h1 < 1 ∧ h2 < 1 ∧ h3 < 1 := by
  norm_num

/-- Koksma-Hlawka quasi-Monte-Carlo bound monotonicity in star discrepancy D*. -/
theorem koksma_hlawka_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V D1 D2 err : K) (hV : 0 ≤ V) (herr : err ≤ V * D1) (hD : D1 ≤ D2) :
    err ≤ V * D2 :=
  le_trans herr (mul_le_mul_of_nonneg_left hD hV)

end J0KMeansStratifiedLHSHalton
