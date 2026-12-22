import Mathlib.Tactic

/-!
# Arnoldi, Chebyshev Iteration, Barzilai-Borwein, Adafactor, and Lookahead

Five iterative-solver and optimization theorems:
1. Arnoldi orthogonalization step eliminates projection along unit vector q.
2. Chebyshev iteration error ratio contracts strictly for 0 <= rho < 1.
3. Barzilai-Borwein secant step minimizes quadratic secant residual.
4. Adafactor rank-1 variance factors preserve row ratios.
5. Lookahead convex update remains inside [min theta phi, max theta phi].
-/

namespace ArnoldiChebyshevBBAdafactorLookahead

theorem arnoldi_orth {ι K : Type*} [CommRing K] (s : Finset ι)
    (q v : ι → K) (hunit : ∑ i ∈ s, q i * q i = 1) :
    let h := ∑ i ∈ s, q i * v i
    ∑ i ∈ s, q i * (v i - h * q i) = 0 := by
  dsimp only
  have hexp : ∀ i, q i * (v i - (∑ j ∈ s, q j * v j) * q i) =
      q i * v i - (∑ j ∈ s, q j * v j) * (q i * q i) := fun i => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit, mul_one, sub_self]

theorem chebyshev_contraction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (rho e0 : K) (k : ℕ)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hk : 1 ≤ k) (he0 : 0 < e0) :
    0 ≤ rho ^ k * e0 ∧ rho ^ k * e0 < e0 := by
  refine ⟨mul_nonneg (pow_nonneg hr0 k) he0.le, ?_⟩
  nlinarith [pow_lt_one₀ hr0 hr1 (by omega : k ≠ 0)]

theorem barzilai_borwein_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ss sy yy alpha : K) (hyy : 0 < yy) :
    let opt := sy / yy
    ss - 2 * opt * sy + opt ^ 2 * yy ≤ ss - 2 * alpha * sy + alpha ^ 2 * yy := by
  dsimp only
  have hdiff :
      (ss - 2 * alpha * sy + alpha ^ 2 * yy) - (ss - 2 * (sy / yy) * sy + (sy / yy) ^ 2 * yy) =
      yy * (alpha - sy / yy) ^ 2 := by
    field_simp [hyy.ne']; ring
  linarith [mul_nonneg hyy.le (sq_nonneg (alpha - sy / yy))]

theorem adafactor_ratio {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 c m : K) (hr1 : 0 < r1) (hr2 : 0 < r2) (hc : 0 < c) (hm : 0 < m) :
    0 < (r1 * c) / m ∧ ((r1 * c) / m) / ((r2 * c) / m) = r1 / r2 :=
  ⟨div_pos (mul_pos hr1 hc) hm, by field_simp [hr2.ne', hc.ne', hm.ne']⟩

theorem lookahead_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (theta phi alpha : K) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let next := theta + alpha * (phi - theta)
    min theta phi ≤ next ∧ next ≤ max theta phi := by
  dsimp only
  rw [show theta + alpha * (phi - theta) = (1 - alpha) * theta + alpha * phi by ring]
  exact ⟨by nlinarith [min_le_left theta phi, min_le_right theta phi],
    by nlinarith [le_max_left theta phi, le_max_right theta phi]⟩

end ArnoldiChebyshevBBAdafactorLookahead
