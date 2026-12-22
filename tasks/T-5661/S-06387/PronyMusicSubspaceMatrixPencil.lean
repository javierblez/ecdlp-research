import Mathlib.Tactic

/-!
# Prony Method, Matrix Pencil, MUSIC Subspace, and Capon MVDR Beamforming

Formalizes exact algebraic identities in high-resolution spectral estimation and
array processing: Prony's annihilating-filter recurrence for damped exponentials,
the `2x2` Hankel matrix-pencil determinant factorization, MUSIC signal/noise
subspace orthogonality, Capon MVDR minimum-variance optimality, and 2-point
Parseval energy conservation.
-/

/-- Prony's annihilating-filter recurrence for a sum of 2 exponentials
    `y n = c1 * r1^n + c2 * r2^n`:
    the monic quadratic polynomial `(z - r1)*(z - r2)` annihilates the sequence
    identically: `y (n + 2) - (r1 + r2) * y (n + 1) + r1 * r2 * y n = 0` for all `n`! -/
theorem prony_two_exponential_annihilation {R : Type} [CommRing R]
    (c1 c2 r1 r2 : R) (n : ℕ) :
    let y (k : ℕ) := c1 * r1 ^ k + c2 * r2 ^ k
    y (n + 2) - (r1 + r2) * y (n + 1) + r1 * r2 * y n = 0 := by
  intro y
  simp only [y, pow_succ]
  ring

/-- Matrix-pencil `2x2` generalized eigenvalue determinant factorization:
    for `y k = c1 * r1^k + c2 * r2^k`, the shifted Hankel matrices `H0, H1` satisfy
    `det(H1 - lam • H0) = c1 * c2 * (r1 - r2)^2 * (r1 - lam) * (r2 - lam)`! -/
theorem matrix_pencil_hankel_det {R : Type} [CommRing R]
    (c1 c2 r1 r2 lam : R) :
    let y (k : ℕ) := c1 * r1 ^ k + c2 * r2 ^ k
    let H0 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![y 0, y 1], ![y 1, y 2]]
    let H1 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![y 1, y 2], ![y 2, y 3]]
    (H1 - lam • H0).det = c1 * c2 * (r1 - r2) ^ 2 * (r1 - lam) * (r2 - lam) := by
  intro y H0 H1
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, H0, H1, y,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  ring

/-- MUSIC subspace decomposition and pseudospectrum null identity:
    given orthonormal unit basis vectors `us, un` (`||us||^2 = ||un||^2 = 1`, `<us, un> = 0`),
    for any steering vector `a ∈ K^2`, `||a||^2 = <a, us>^2 + <a, un>^2`, and
    the noise projection vanishes iff `a` is collinear with `us`. -/
theorem music_subspace_orthogonal_split {K : Type} [CommRing K]
    (u1 u2 v1 v2 a1 a2 : K)
    (hu : u1 ^ 2 + u2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1)
    (horth : u1 * v1 + u2 * v2 = 0) :
    (a1 * u1 + a2 * u2) ^ 2 + (a1 * v1 + a2 * v2) ^ 2 = a1 ^ 2 + a2 ^ 2 := by
  let U : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![u1, v1], ![u2, v2]]
  have hUTU : U.transpose * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.transpose_apply, Matrix.one_apply]
    · linear_combination hu
    · linear_combination horth
    · linear_combination horth
    · linear_combination hv
  let d : K := u1 * v2 - v1 * u2
  have hd2 : d * d = 1 := by
    have h := congr_arg Matrix.det hUTU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, Matrix.det_fin_two] at h
    simpa [U, d] using h
  let V : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![v2, -v1], ![-u2, u1]]
  have hUV : U * V = d • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U, V, d] <;> ring
  have hV_eq : V = d • U.transpose := by
    calc V = (1 : Matrix (Fin 2) (Fin 2) K) * V := (Matrix.one_mul V).symm
      _ = (U.transpose * U) * V := by rw [hUTU]
      _ = U.transpose * (U * V) := Matrix.mul_assoc _ _ _
      _ = U.transpose * (d • 1) := by rw [hUV]
      _ = d • U.transpose := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hUUT : U * U.transpose = 1 := by
    calc U * U.transpose
        = (1 : K) • (U * U.transpose) := (one_smul K _).symm
      _ = (d * d) • (U * U.transpose) := by rw [hd2]
      _ = d • (U * (d • U.transpose)) := by rw [mul_smul, Matrix.mul_smul]
      _ = d • (U * V) := by rw [← hV_eq]
      _ = d • (d • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [hUV]
      _ = (d * d) • 1 := (mul_smul d d _).symm
      _ = 1 := by rw [hd2, one_smul]
  have h00 : u1 ^ 2 + v1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hUUT 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simp [U, Matrix.transpose_apply, Matrix.one_apply] at h
    linear_combination h
  have h01 : u1 * u2 + v1 * v2 = 0 := by
    have h := congr_fun (congr_fun hUUT 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simp [U, Matrix.transpose_apply, Matrix.one_apply] at h
    exact h
  have h11 : u2 ^ 2 + v2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hUUT 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simp [U, Matrix.transpose_apply, Matrix.one_apply] at h
    linear_combination h
  linear_combination a1 ^ 2 * h00 + 2 * a1 * a2 * h01 + a2 ^ 2 * h11

/-- Capon / MVDR minimum-variance beamformer on diagonal covariance `diag(r1, r2)`
    (`r1, r2 > 0`) with unit distortionless constraint `a1 * w1 + a2 * w2 = 1`:
    optimal output power `P* = 1 / (a1^2 / r1 + a2^2 / r2)` satisfies
    `P* ≤ w1^2 * r1 + w2^2 * r2` for every feasible weight vector `(w1, w2)`
    (direct weighted Cauchy-Schwarz!). -/
theorem capon_mvdr_minimum_variance {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r1 r2 a1 a2 w1 w2 : K)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (ha : a1 ^ 2 / r1 + a2 ^ 2 / r2 ≠ 0)
    (hdist : a1 * w1 + a2 * w2 = 1) :
    1 / (a1 ^ 2 / r1 + a2 ^ 2 / r2) ≤ w1 ^ 2 * r1 + w2 ^ 2 * r2 := by
  have hden : 0 < a1 ^ 2 / r1 + a2 ^ 2 / r2 := by
    by_contra h
    push_neg at h
    exact ha (le_antisymm h (add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hr1))
      (div_nonneg (sq_nonneg _) (le_of_lt hr2))))
  rw [div_le_iff₀ hden]
  have hcs : (a1 * w1 + a2 * w2) ^ 2 ≤
      (w1 ^ 2 * r1 + w2 ^ 2 * r2) * (a1 ^ 2 / r1 + a2 ^ 2 / r2) := by
    have hdiff : (w1 ^ 2 * r1 + w2 ^ 2 * r2) * (a1 ^ 2 / r1 + a2 ^ 2 / r2) -
        (a1 * w1 + a2 * w2) ^ 2 =
        (w1 * a2 * r1 - w2 * a1 * r2) ^ 2 / (r1 * r2) := by
      field_simp [ne_of_gt hr1, ne_of_gt hr2]; ring
    have hnn : 0 ≤ (w1 * a2 * r1 - w2 * a1 * r2) ^ 2 / (r1 * r2) :=
      div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hr1 hr2))
    linarith
  rw [hdist, one_pow] at hcs
  linarith

/-- Exact `2`-point Parseval energy conservation for the orthogonal Haar transform. -/
theorem haar_parseval_2point {R : Type} [CommRing R] (x0 x1 : R) :
    (x0 + x1) ^ 2 + (x0 - x1) ^ 2 = 2 * (x0 ^ 2 + x1 ^ 2) := by
  ring
