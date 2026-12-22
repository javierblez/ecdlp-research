import Mathlib.Tactic

/-!
# Sherman-Morrison, Woodbury, Sylvester, Kronecker/Hadamard, and Schur Complements

Formalizes exact block and rank-1 matrix identities: the `2x2` Sherman-Morrison
rank-1 inverse update, the matrix determinant lemma, Sylvester equation
uniqueness for `2x2` diagonal systems, Hadamard/Schur SPD closure and Kronecker
trace multiplicativity, and the block Schur complement determinant identity.
-/

/-- Sherman-Morrison rank-1 inverse update on diagonal `A = diag(a, b)` (`a, b ≠ 0`):
    if `den = 1 + u1*v1/a + u2*v2/b ≠ 0`, then
    `M = A + u * v^T` and `Minv = A⁻¹ - (A⁻¹ u v^T A⁻¹) / den` satisfy `M * Minv = I`. -/
theorem sherman_morrison_2x2_inverse {K : Type} [Field K]
    (a b u1 u2 v1 v2 : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hden : 1 + u1 * v1 / a + u2 * v2 / b ≠ 0) :
    let den := 1 + u1 * v1 / a + u2 * v2 / b
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![a + u1 * v1, u1 * v2], ![u2 * v1, b + u2 * v2]]
    let Minv : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![1 / a - u1 * v1 / (a ^ 2 * den), -(u1 * v2) / (a * b * den)],
        ![-(u2 * v1) / (a * b * den), 1 / b - u2 * v2 / (b ^ 2 * den)]]
    M * Minv = (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro den M Minv
  have hd0 : den ≠ 0 := hden
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [M, Minv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
     field_simp [ha, hb, hd0];
     simp only [den];
     field_simp [ha, hb];
     ring)

/-- Woodbury matrix determinant lemma on `2x2` diagonal `A = diag(a, b)`:
    `det(A + u * v^T) = a * b * (1 + u1 * v1 / a + u2 * v2 / b)`. -/
theorem woodbury_matrix_determinant_lemma {K : Type} [Field K]
    (a b u1 u2 v1 v2 : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![a + u1 * v1, u1 * v2], ![u2 * v1, b + u2 * v2]]
    M.det = a * b * (1 + u1 * v1 / a + u2 * v2 / b) := by
  intro M
  rw [Matrix.det_fin_two]
  simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  field_simp [ha, hb]
  ring

/-- Sylvester equation uniqueness on `2x2` diagonal `A = diag(a1, a2)`, `B = diag(b1, b2)`:
    if `a_i + b_j ≠ 0` for all `i, j ∈ {1, 2}`, then `A X + X B = C` has a unique
    closed-form entrywise solution `X_{ij} = C_{ij} / (a_i + b_j)`. -/
theorem sylvester_equation_2x2_unique {K : Type} [Field K]
    (a1 a2 b1 b2 : K) (C X : Matrix (Fin 2) (Fin 2) K)
    (h11 : a1 + b1 ≠ 0) (h12 : a1 + b2 ≠ 0) (h21 : a2 + b1 ≠ 0) (h22 : a2 + b2 ≠ 0)
    (hsol : let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a1, 0], ![0, a2]]
            let B : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![b1, 0], ![0, b2]]
            A * X + X * B = C) :
    X = Matrix.of ![![C 0 0 / (a1 + b1), C 0 1 / (a1 + b2)],
                    ![C 1 0 / (a2 + b1), C 1 1 / (a2 + b2)]] := by
  ext i j
  have hij := congr_fun (congr_fun hsol i) j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact (eq_div_iff h11).mpr (by linear_combination hij)
  · exact (eq_div_iff h12).mpr (by linear_combination hij)
  · exact (eq_div_iff h21).mpr (by linear_combination hij)
  · exact (eq_div_iff h22).mpr (by linear_combination hij)

/-- Schur/Hadamard product theorem for `2x2` SPD matrices and Kronecker trace
    multiplicativity: if `A = [[a1, b1], [b1, d1]]` and `B = [[a2, b2], [b2, d2]]`
    are both SPD (`a_i, d_i > 0`, `a_i * d_i > b_i^2`), then `A ∘ B` is SPD and
    `(a1 + d1) * (a2 + d2) = a1*a2 + a1*d2 + d1*a2 + d1*d2`. -/
theorem hadamard_spd_and_kronecker_trace {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 b1 d1 a2 b2 d2 : K)
    (ha1 : 0 < a1) (hd1 : 0 < d1) (hdet1 : b1 ^ 2 < a1 * d1)
    (ha2 : 0 < a2) (hd2 : 0 < d2) (hdet2 : b2 ^ 2 < a2 * d2) :
    0 < a1 * a2 ∧
    (b1 * b2) ^ 2 < (a1 * a2) * (d1 * d2) ∧
    (a1 + d1) * (a2 + d2) = a1 * a2 + a1 * d2 + d1 * a2 + d1 * d2 := by
  refine ⟨mul_pos ha1 ha2, ?_, by ring⟩
  have hb1 : 0 ≤ b1 ^ 2 := sq_nonneg b1
  have hb2 : 0 ≤ b2 ^ 2 := sq_nonneg b2
  have hmul : b1 ^ 2 * b2 ^ 2 < (a1 * d1) * (a2 * d2) := by
    calc b1 ^ 2 * b2 ^ 2
        ≤ b1 ^ 2 * (a2 * d2) := mul_le_mul_of_nonneg_left (le_of_lt hdet2) hb1
      _ < (a1 * d1) * (a2 * d2) := mul_lt_mul_of_pos_right hdet1 (mul_pos ha2 hd2)
  linarith [show (b1 * b2) ^ 2 = b1 ^ 2 * b2 ^ 2 by ring,
    show (a1 * a2) * (d1 * d2) = (a1 * d1) * (a2 * d2) by ring]

/-- Block Schur complement determinant identity on `2x2` scalar blocks:
    `det([[a, b], [c, d]]) = a * (d - c * b / a)` whenever `a ≠ 0`. -/
theorem schur_complement_det_2x2 {K : Type} [Field K] (a b c d : K) (ha : a ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a, b], ![c, d]]
    M.det = a * (d - c * b / a) := by
  intro M
  rw [Matrix.det_fin_two]
  simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  field_simp [ha]
