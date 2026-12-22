import Mathlib.Tactic

/-!
# Preconditioner, LU Decomposition, QR Decomposition, Hessenberg, and Lanczos

Five numerical linear algebra matrix-factorization theorems:
1. Diagonal Jacobi preconditioner M^{-1} A scales diagonal entries to 1 exactly.
2. 2x2 Doolittle LU decomposition reconstructs [[a, b], [c, d]] and preserves determinant.
3. 2x2 orthogonal QR-style factor Q with c^2 + s^2 = 1 preserves Euclidean vector norm.
4. Upper Hessenberg entry condition (i > j + 1 -> H i j = 0) holds for any tridiagonal matrix.
5. Lanczos tridiagonal 2x2 matrix is symmetric and its determinant equals a1 * a2 - b^2.
-/

namespace J0PreconditionLUQRHessenbergLanczos

/-- Diagonal preconditioner M^{-1} = diag(1 / d_i) sends diag(d_i) to the identity matrix. -/
theorem preconditioner_diag_identity {n : ℕ} {K : Type*} [Field K]
    (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = (1 : Matrix (Fin n) (Fin n) K) := by
  rw [Matrix.diagonal_mul_diagonal]
  have hfn : (fun i => (d i)⁻¹ * d i) = fun _ => (1 : K) :=
    funext fun i => inv_mul_cancel₀ (hd i)
  rw [hfn, Matrix.diagonal_one]

/-- 2x2 Doolittle LU decomposition reconstructs [[a, b], [c, d]] and matches det = a*d - b*c. -/
theorem lu_two_by_two_exact {K : Type*} [Field K] (a b c d : K) (ha : a ≠ 0) :
    let L : Matrix (Fin 2) (Fin 2) K := !![1, 0; c / a, 1]
    let U : Matrix (Fin 2) (Fin 2) K := !![a, b; 0, d - c * b / a]
    (L * U) 0 0 = a ∧ (L * U) 0 1 = b ∧ (L * U) 1 0 = c ∧ (L * U) 1 1 = d ∧
      L.det * U.det = a * d - b * c := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [ha]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [ha]; ring
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp; field_simp [ha]

/-- 2x2 plane rotation (c^2 + s^2 = 1) in QR decomposition preserves squared Euclidean norm. -/
theorem qr_rotation_preserves_norm {K : Type*} [CommRing K]
    (c s x y : K) (horth : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
      = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [horth, one_mul]

/-- Every symmetric tridiagonal matrix (|i - j| > 1 -> A i j = 0) is upper Hessenberg. -/
theorem tridiagonal_is_hessenberg {n : ℕ} {K : Type*} [Zero K]
    (A : Matrix (Fin n) (Fin n) K)
    (htri : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    ∀ i j : Fin n, j.val + 1 < i.val → A i j = 0 :=
  fun i j h => htri i j (Or.inr h)

/-- Symmetric 2x2 Lanczos tridiagonal matrix equals its transpose and has det = a1*a2 - b^2. -/
theorem lanczos_two_by_two_sym_det {K : Type*} [CommRing K] (a1 a2 b : K) :
    let T : Matrix (Fin 2) (Fin 2) K := !![a1, b; b, a2]
    T.transpose = T ∧ T.det = a1 * a2 - b ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · rw [Matrix.det_fin_two]; simp; ring

end J0PreconditionLUQRHessenbergLanczos
