import Mathlib.Tactic

/-!
# Householder Reflectors, Givens Rotations, Cholesky, and Gram-Schmidt QR

Formalizes exact algebraic invariants of `2x2` Householder reflections (symmetry,
orthogonality, `det = -1`, `tr = 0`), Givens rotations (`det = 1`, orthogonality,
zeroing the lower entry), Cholesky `L * L^T` SPD determinant positivity, and
Gram-Schmidt orthogonality.
-/

/-- `2x2` Householder reflector `H = I - (2 / (u^2 + v^2)) * [u, v]^T [u, v]`:
    symmetric, orthogonal (`H^2 = I`), trace `0`, and determinant `-1` whenever `u^2 + v^2 != 0`. -/
theorem householder_2x2_invariants {K : Type} [Field K] [CharZero K]
    (u v : K) (hnorm : u ^ 2 + v ^ 2 ≠ 0) :
    let s := u ^ 2 + v ^ 2
    let H : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![1 - 2 * u ^ 2 / s, -2 * u * v / s],
        ![-2 * u * v / s, 1 - 2 * v ^ 2 / s]]
    H.transpose = H ∧
    H * H = (1 : Matrix (Fin 2) (Fin 2) K) ∧
    Matrix.trace H = 0 ∧
    H.det = -1 := by
  intro s H
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [H, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]; try norm_num;
       all_goals (field_simp [show s ≠ 0 from hnorm]; simp only [s]; ring))
  · simp only [H, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue]
    field_simp [show s ≠ 0 from hnorm]; simp only [s]; ring
  · rw [Matrix.det_fin_two]
    simp only [H, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue]
    field_simp [show s ≠ 0 from hnorm]; simp only [s]; ring

/-- `2x2` Givens rotation `G = [[c, -s], [s, c]]` with `c^2 + s^2 = 1`:
    orthogonal (`G^T * G = I`), `det(G) = 1`, preserves Euclidean norm, and zeros the
    second coordinate of `(x, y)` for `(c, s) = (x / r, -y / r)` when `r^2 = x^2 + y^2`. -/
theorem givens_rotation_2x2_invariants {K : Type} [Field K]
    (c s x y r : K) (hunit : c ^ 2 + s ^ 2 = 1) (hr : r ≠ 0) (hr2 : r ^ 2 = x ^ 2 + y ^ 2) :
    let G : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![c, -s], ![s, c]]
    G.det = 1 ∧
    G.transpose * G = (1 : Matrix (Fin 2) (Fin 2) K) ∧
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 ∧
    ((-y / r) * x + (x / r) * y = 0) := by
  intro G
  refine ⟨by rw [Matrix.det_fin_two]; simp [G]; linear_combination hunit, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hunit
    · ring
    · ring
    · linear_combination hunit
  · linear_combination (x ^ 2 + y ^ 2) * hunit
  · field_simp [hr]; ring

/-- `2x2` Cholesky factorization `A = L * L^T` for lower-triangular `L = [[l11, 0], [l21, l22]]`:
    exact matrix entries, `det(A) = (l11 * l22)^2`, and strict positivity when `l11, l22 != 0`. -/
theorem cholesky_2x2_spd {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l11 l21 l22 : K) (h1 : l11 ≠ 0) (h2 : l22 ≠ 0) :
    let L : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![l11, 0], ![l21, l22]]
    let A := L * L.transpose
    A = Matrix.of ![![l11 ^ 2, l11 * l21], ![l11 * l21, l21 ^ 2 + l22 ^ 2]] ∧
    0 < A 0 0 ∧
    0 < A.det := by
  intro L A
  have hA : A = Matrix.of ![![l11 ^ 2, l11 * l21], ![l11 * l21, l21 ^ 2 + l22 ^ 2]] := by
    ext i j
    simp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp [L, Matrix.transpose_apply]; try ring)
  refine ⟨hA, by rw [hA]; simp; exact sq_pos_of_ne_zero h1, ?_⟩
  rw [hA, Matrix.det_fin_two]; simp
  have hpos : 0 < (l11 * l22) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h1 h2)
  nlinarith

/-- Gram-Schmidt orthogonalization in `R^3`: given nonzero `v1`, projecting out its
    component from `v2` yields `u2 = v2 - (<v1, v2> / <v1, v1>) * v1` strictly
    orthogonal to `v1` (`<v1, u2> = 0`). -/
theorem gram_schmidt_orthogonal_r3 {K : Type} [Field K]
    (x1 y1 z1 x2 y2 z2 : K) (hn : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 ≠ 0) :
    let c := (x1 * x2 + y1 * y2 + z1 * z2) / (x1 ^ 2 + y1 ^ 2 + z1 ^ 2)
    x1 * (x2 - c * x1) + y1 * (y2 - c * y1) + z1 * (z2 - c * z1) = 0 := by
  intro c
  simp only [c]
  field_simp [hn]
  ring

/-- `QR` `2x2` determinant identity: if `A = Q * R` with `Q` orthogonal (`Q^T * Q = I`)
    and `R = [[r11, r12], [0, r22]]`, then `det(A)^2 = (r11 * r22)^2`. -/
theorem qr_2x2_det_square {R : Type} [CommRing R]
    (Q : Matrix (Fin 2) (Fin 2) R) (r11 r12 r22 : R)
    (horth : Q.transpose * Q = 1) :
    let Rm : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![r11, r12], ![0, r22]]
    (Q * Rm).det ^ 2 = (r11 * r22) ^ 2 := by
  intro Rm
  have hqdet : Q.det ^ 2 = 1 := by
    have h := congr_arg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linear_combination h
  have hrdet : Rm.det = r11 * r22 := by rw [Matrix.det_fin_two]; simp [Rm]
  rw [Matrix.det_mul, hrdet, mul_pow, hqdet, one_mul]
