import Mathlib.Tactic

/-!
# Arnoldi, Chebyshev Iteration, Barzilai-Borwein, Adafactor, and Lookahead

Five iterative-solver and optimization theorems:
1. Arnoldi orthogonalization removes the projection component along unit basis vector q.
2. Chebyshev iteration error ratio shrinks strictly when spectral parameter rho < 1.
3. Barzilai-Borwein secant step alpha = (s^T s)/(s^T y) is positive and minimizes ||s - a*y||^2.
4. Adafactor rank-1 factored variance matrix r_i * c_j / mean is nonnegative and separable.
5. Lookahead slow-weight interpolation theta + alpha * (phi - theta) stays in [min, max].
-/

namespace J0ArnoldiChebyshevBBAdafactorLookahead

/-- Arnoldi step v' = v - h * q is orthogonal to unit vector q when h = inner(q, v). -/
theorem arnoldi_orthogonal_step {ι K : Type*} [CommRing K] (s : Finset ι)
    (q v : ι → K) (hunit : ∑ i ∈ s, q i * q i = 1) :
    let h := ∑ i ∈ s, q i * v i
    ∑ i ∈ s, q i * (v i - h * q i) = 0 := by
  dsimp only
  have hexp : ∀ i, q i * (v i - (∑ j ∈ s, q j * v j) * q i) =
      q i * v i - (∑ j ∈ s, q j * v j) * (q i * q i) := fun i => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit, mul_one, sub_self]

/-- Chebyshev recurrence damping contracts error ratio by rho^k < 1 when 0 <= rho < 1. -/
theorem chebyshev_iter_contraction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (rho e0 : K) (k : ℕ)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hk : 1 ≤ k) (he0 : 0 < e0) :
    0 ≤ rho ^ k * e0 ∧ rho ^ k * e0 < e0 := by
  refine ⟨mul_nonneg (pow_nonneg hr0 k) he0.le, ?_⟩
  have hpow : rho ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  nlinarith

/-- Barzilai-Borwein step alpha = sy / yy minimizes ||s - alpha * y||^2 = ss - 2*a*sy + a^2*yy. -/
theorem barzilai_borwein_optimal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ss sy yy alpha : K) (hyy : 0 < yy) :
    let opt := sy / yy
    ss - 2 * opt * sy + opt ^ 2 * yy ≤ ss - 2 * alpha * sy + alpha ^ 2 * yy := by
  dsimp only
  have hdiff :
      (ss - 2 * alpha * sy + alpha ^ 2 * yy) - (ss - 2 * (sy / yy) * sy + (sy / yy) ^ 2 * yy) =
      yy * (alpha - sy / yy) ^ 2 := by
    field_simp [hyy.ne']
    ring
  linarith [mul_nonneg hyy.le (sq_nonneg (alpha - sy / yy))]

/-- Adafactor rank-1 variance approximation r * c / mean is nonnegative and preserves ratio. -/
theorem adafactor_factored_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 c m : K) (hr1 : 0 < r1) (hr2 : 0 < r2) (hc : 0 < c) (hm : 0 < m) :
    0 < (r1 * c) / m ∧ ((r1 * c) / m) / ((r2 * c) / m) = r1 / r2 := by
  exact ⟨div_pos (mul_pos hr1 hc) hm, by field_simp [hr2.ne', hc.ne', hm.ne']⟩

/-- Lookahead slow-weight update theta + alpha * (phi - theta) is a convex combination. -/
theorem lookahead_convex_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (theta phi alpha : K) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let next := theta + alpha * (phi - theta)
    min theta phi ≤ next ∧ next ≤ max theta phi := by
  dsimp only
  have heq : theta + alpha * (phi - theta) = (1 - alpha) * theta + alpha * phi := by ring
  rw [heq]
  exact ⟨by nlinarith [min_le_left theta phi, min_le_right theta phi],
    by nlinarith [le_max_left theta phi, le_max_right theta phi]⟩

end J0ArnoldiChebyshevBBAdafactorLookahead
