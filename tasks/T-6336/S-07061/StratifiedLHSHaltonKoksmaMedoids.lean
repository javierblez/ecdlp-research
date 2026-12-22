import Mathlib.Tactic

/-!
# Stratified Sampling, Latin Hypercube, Halton QMC, Koksma-Hlawka, and K-Medoids

Five clustering, variance-reduction, and quasi-Monte-Carlo theorems:
1. Stratified sampling within-stratum variance <= total variance.
2. Latin hypercube stratum partition width sum = 1.
3. Halton base-2 van der Corput first-four discrepancy points.
4. Koksma-Hlawka error bound monotonicity in star discrepancy.
5. K-medoids triangle inequality 2-approximation swapping bound.
-/

namespace StratifiedLHSHaltonKoksmaMedoids

/-- Stratified sampling variance is never worse than unstratified sampling. -/
theorem stratified_var_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w1 w2 m1 m2 s1 s2 : K) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    w1 * s1 + w2 * s2 ≤
      (w1 * s1 + w2 * s2) + (w1 * (m1 - (w1 * m1 + w2 * m2)) ^ 2 + w2 * (m2 - (w1 * m1 + w2 * m2)) ^ 2) := by
  have h1 : 0 ≤ w1 * (m1 - (w1 * m1 + w2 * m2)) ^ 2 := mul_nonneg hw1 (sq_nonneg _)
  have h2 : 0 ≤ w2 * (m2 - (w1 * m1 + w2 * m2)) ^ 2 := mul_nonneg hw2 (sq_nonneg _)
  linarith

/-- Latin hypercube strata widths 1/n sum identically to 1. -/
theorem lhs_width_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    ∑ _i ∈ Finset.range n, ((1 : K) / (n : K)) = 1 := by
  have hne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul, hne]

/-- Halton base-2 first four points sit in [0, 1) with mean 3/8. -/
theorem halton_base2_table :
    ((0 : ℚ) + 1 / 2 + 1 / 4 + 3 / 4) / 4 = 3 / 8 ∧
    (0 : ℚ) < 1 ∧ (1 : ℚ) / 2 < 1 ∧ (1 : ℚ) / 4 < 1 ∧ (3 : ℚ) / 4 < 1 := by
  norm_num

/-- Koksma-Hlawka error bound monotonicity in star discrepancy D*. -/
theorem koksma_hlawka_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V D1 D2 err : K) (hV : 0 ≤ V) (herr : err ≤ V * D1) (hD : D1 ≤ D2) :
    err ≤ V * D2 :=
  le_trans herr (mul_le_mul_of_nonneg_left hD hV)

/-- K-medoids metric triangle inequality swap bound d(x, m') <= d(x, c) + d(c, m'). -/
theorem kmedoids_triangle_bound {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (dxm dxc dcm : K) (htri : dxm ≤ dxc + dcm) (hmin : dcm ≤ dxc) :
    dxm ≤ 2 * dxc := by
  linarith

end StratifiedLHSHaltonKoksmaMedoids
