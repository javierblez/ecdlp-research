import Mathlib.Tactic

/-!
# Preconditioner, LU Decomposition, QR Decomposition, Hessenberg, and Lanczos

Five numerical linear algebra factorization theorems:
1. Diagonal preconditioner inverts any nonsingular diagonal matrix to identity.
2. 2x2 Doolittle LU decomposition reconstructs entries and determinant.
3. 2x2 plane rotation (c^2 + s^2 = 1) preserves Euclidean norm.
4. Every tridiagonal matrix is upper Hessenberg.
5. 2x2 symmetric Lanczos matrix matches its transpose with det = a1*a2 - b^2.
-/

namespace PreconditionLUQRHessenbergLanczos

/-- Diagonal Jacobi preconditioner maps diag(d) to the identity matrix. -/
theorem precond_diag_inv {n : ℕ} {K : Type*} [Field K]
    (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = (1 : Matrix (Fin n) (Fin n) K) := by
  rw [Matrix.diagonal_mul_diagonal]
  have hfn : (fun i => (d i)⁻¹ * d i) = fun _ => (1 : K) :=
    funext fun i => inv_mul_cancel₀ (hd i)
  rw [hfn, Matrix.diagonal_one]

/-- 2x2 Doolittle LU factorization reconstructs [[a, b], [c, d]] and det = a*d - b*c. -/
theorem lu_two_by_two {K : Type*} [Field K] (a b c d : K) (ha : a ≠ 0) :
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

/-- 2x2 QR plane rotation preserves squared Euclidean norm. -/
theorem qr_plane_rotation_norm {K : Type*} [CommRing K]
    (c s x y : K) (horth : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
      = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [horth, one_mul]

/-- Tridiagonal matrices automatically satisfy the upper Hessenberg sparsity condition. -/
theorem tridiagonal_hessenberg {n : ℕ} {K : Type*} [Zero K]
    (A : Matrix (Fin n) (Fin n) K)
    (htri : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    ∀ i j : Fin n, j.val + 1 < i.val → A i j = 0 :=
  fun i j h => htri i j (Or.inr h)

/-- 2x2 symmetric Lanczos matrix satisfies T^T = T and det = a1*a2 - b^2. -/
theorem lanczos_sym_det {K : Type*} [CommRing K] (a1 a2 b : K) :
    let T : Matrix (Fin 2) (Fin 2) K := !![a1, b; b, a2]
    T.transpose = T ∧ T.det = a1 * a2 - b ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · rw [Matrix.det_fin_two]; simp; ring

end PreconditionLUQRHessenbergLanczos
