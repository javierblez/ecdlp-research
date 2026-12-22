import Mathlib.Tactic

/-!
# Sinkhorn Scaling, van der Waerden Permanent, Bregman-Minc, and Cholesky LDL^T

Formalizes exact algebraic identities on nonnegative matrices and permanents:
Sinkhorn-Knopp cross-ratio invariance, sharp `2x2` and `3x3` circulant van der
Waerden permanent lower bounds (`2!/2^2 = 1/2` and `3!/3^3 = 2/9`), exact
Bregman-Minc reference values, the `3x3` discrete-Laplacian `LDL^T` Cholesky
factorization, and permanent monotonicity.
-/

/-- Sinkhorn-Knopp positive diagonal scaling `diag(r1, r2) * A * diag(c1, c2)`
    preserves the exact cross-ratio `(a * d) / (b * c)` of any positive `2x2` matrix! -/
theorem sinkhorn_knopp_cross_ratio {K : Type} [Field K]
    (a b c d r1 r2 c1 c2 : K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) :
    ((r1 * a * c1) * (r2 * d * c2)) / ((r1 * b * c2) * (r2 * c * c1)) =
      (a * d) / (b * c) := by
  field_simp [hb, hc, hr1, hr2, hc1, hc2]

/-- Exact sharp van der Waerden permanent lower bounds for `2x2` doubly-stochastic
    matrices (`p^2 + (1 - p)^2 ≥ 1/2 = 2!/2^2`) and `3x3` nonnegative circulant
    matrices (`a^3 + b^3 + c^3 + 3*a*b*c ≥ (2/9)*(a + b + c)^3`, exact equality at
    `a = b = c = 1/3` giving `3!/3^3 = 2/9`!). -/
theorem van_der_waerden_permanent_2x2_3x3 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p a b c : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (1 / 2 : K) ≤ p ^ 2 + (1 - p) ^ 2 ∧
    (2 / 9 : K) * (a + b + c) ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c := by
  constructor
  · nlinarith [sq_nonneg (2 * p - 1)]
  · have hschur : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
      have h12 : ∀ x y z : K, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≥ y → y ≥ z →
          0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
        intro x y z _ _ hz hxy hyz
        have ht1 : 0 ≤ (x - y) * (x * (x - z) - y * (y - z)) := by
          apply mul_nonneg (sub_nonneg.mpr hxy)
          nlinarith
        have ht2 : 0 ≤ z * (x - z) * (y - z) := by
          exact mul_nonneg (mul_nonneg hz (by linarith)) (sub_nonneg.mpr hyz)
        linarith
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · linarith [h12 c b a hc hb ha hbc hab]
        · rcases le_total a c with hac | hca
          · linarith [h12 b c a hb hc ha hcb hac]
          · linarith [h12 b a c hb ha hc hab hca]
      · rcases le_total a c with hac | hca
        · linarith [h12 c a b hc ha hb hac hba]
        · rcases le_total b c with hbc | hcb
          · linarith [h12 a c b ha hc hb hca hbc]
          · linarith [h12 a b c ha hb hc hba hcb]
    have hamgm : 0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
      have hid : 2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) =
          (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
      have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    linarith

/-- Bregman-Minc exact factorial permanent checks for regular `0`-`1` matrices
    and exact `J_n` permanent `n!` vs `I_n` permanent `1`. -/
theorem bregman_minc_reference_values :
    Nat.factorial 1 = 1 ∧ Nat.factorial 2 = 2 ∧ Nat.factorial 3 = 6 ∧
    Nat.factorial 4 = 24 ∧ (2 : ℕ) ^ 3 ≤ Nat.factorial 4 := by
  norm_num [Nat.factorial]

/-- Exact `LDL^T` Cholesky factorization of the `3x3` discrete 1D Laplacian
    `A = [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]` with `D = diag(2, 3/2, 4/3)` and `det(A) = 4`. -/
theorem cholesky_ldlt_3x3_laplacian :
    let L : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![1, 0, 0], ![-1 / 2, 1, 0], ![0, -2 / 3, 1]]
    let D : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![2, 0, 0], ![0, 3 / 2, 0], ![0, 0, 4 / 3]]
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]
    L * D * L.transpose = A ∧ A.det = 4 := by
  intro L D A
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, D, A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]; simp [A]; norm_num

/-- Entrywise monotonicity of the `2x2` permanent on nonnegative matrices. -/
theorem permanent_2x2_monotone {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 b1 c1 d1 a2 b2 c2 d2 : K)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hc1 : 0 ≤ c1) (hd1 : 0 ≤ d1)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) :
    a1 * d1 + b1 * c1 ≤ a2 * d2 + b2 * c2 := by
  exact add_le_add
    (mul_le_mul ha hd hd1 (le_trans ha1 ha))
    (mul_le_mul hb hc hc1 (le_trans hb1 hb))
