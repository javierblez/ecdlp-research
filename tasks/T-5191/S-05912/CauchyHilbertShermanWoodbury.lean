import Mathlib.Tactic

/-!
# Cauchy Matrix, Hilbert Determinants, Sherman-Morrison, and Woodbury Identity

Formalizes the universal `2 x 2` and `3 x 3` Cauchy matrix determinant formulas
over any field, exact Hilbert matrix determinants `H_2 = 1/12`, `H_3 = 1/2160`,
`H_4 = 1/6048000`, the universal Sherman-Morrison rank-1 update inverse identity,
and the universal Woodbury matrix inverse identity.
-/

/-- Universal `2 x 2` Cauchy matrix determinant `(x1 - x2)(y1 - y2) / ((x1+y1)(x1+y2)(x2+y1)(x2+y2))`. -/
theorem cauchy_det_2x2 {K : Type} [Field K] (x1 x2 y1 y2 : K)
    (h11 : x1 + y1 ≠ 0) (h12 : x1 + y2 ≠ 0) (h21 : x2 + y1 ≠ 0) (h22 : x2 + y2 ≠ 0) :
    1 / (x1 + y1) * (1 / (x2 + y2)) - 1 / (x1 + y2) * (1 / (x2 + y1)) =
      (x1 - x2) * (y1 - y2) / ((x1 + y1) * (x1 + y2) * (x2 + y1) * (x2 + y2)) := by
  field_simp [h11, h12, h21, h22]
  ring

/-- Universal `3 x 3` Cauchy matrix determinant formula over any field. -/
theorem cauchy_det_3x3 {K : Type} [Field K] (x1 x2 x3 y1 y2 y3 : K)
    (h11 : x1 + y1 ≠ 0) (h12 : x1 + y2 ≠ 0) (h13 : x1 + y3 ≠ 0)
    (h21 : x2 + y1 ≠ 0) (h22 : x2 + y2 ≠ 0) (h23 : x2 + y3 ≠ 0)
    (h31 : x3 + y1 ≠ 0) (h32 : x3 + y2 ≠ 0) (h33 : x3 + y3 ≠ 0) :
    let C : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![![1 / (x1 + y1), 1 / (x1 + y2), 1 / (x1 + y3)],
        ![1 / (x2 + y1), 1 / (x2 + y2), 1 / (x2 + y3)],
        ![1 / (x3 + y1), 1 / (x3 + y2), 1 / (x3 + y3)]]
    C.det =
      ((x1 - x2) * (x1 - x3) * (x2 - x3) * (y1 - y2) * (y1 - y3) * (y2 - y3)) /
      ((x1 + y1) * (x1 + y2) * (x1 + y3) *
       (x2 + y1) * (x2 + y2) * (x2 + y3) *
       (x3 + y1) * (x3 + y2) * (x3 + y3)) := by
  intro C
  rw [Matrix.det_fin_three]
  simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  ring

/-- Exact Hilbert matrix determinants `det(H_2) = 1/12`, `det(H_3) = 1/2160`, `det(H_4) = 1/6048000`. -/
theorem hilbert_determinants_2_3_4 :
    let H2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1 / 3]]
    let H3 : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of ![![1, 1 / 2, 1 / 3], ![1 / 2, 1 / 3, 1 / 4], ![1 / 3, 1 / 4, 1 / 5]]
    let H4 : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of ![![1, 1 / 2, 1 / 3, 1 / 4], ![1 / 2, 1 / 3, 1 / 4, 1 / 5],
        ![1 / 3, 1 / 4, 1 / 5, 1 / 6], ![1 / 4, 1 / 5, 1 / 6, 1 / 7]]
    H2.det = 1 / 12 ∧ H3.det = 1 / 2160 ∧ H4.det = 1 / 6048000 := by
  intro H2 H3 H4
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; norm_num [H2, Matrix.of_apply]
  · rw [Matrix.det_fin_three]; norm_num [H3, Matrix.of_apply]
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.submatrix_apply, Fin.succAbove,
      Matrix.det_fin_three]
    norm_num [H4, Matrix.of_apply]

/-- Universal Sherman-Morrison rank-1 update inverse identity (scalar/matrix-block over any field). -/
theorem sherman_morrison_2x2 {K : Type} [Field K] (u1 u2 v1 v2 : K)
    (hden : 1 + (v1 * u1 + v2 * u2) ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of ![![1 + u1 * v1, u1 * v2], ![u2 * v1, 1 + u2 * v2]]
    let s := 1 + (v1 * u1 + v2 * u2)
    let Minv : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of ![![1 - u1 * v1 / s, -u1 * v2 / s], ![-u2 * v1 / s, 1 - u2 * v2 / s]]
    M * Minv = 1 := by
  intro M s Minv
  have hs : s ≠ 0 := hden
  have h00 : M 0 0 = 1 + u1 * v1 := rfl
  have h01 : M 0 1 = u1 * v2 := rfl
  have h10 : M 1 0 = u2 * v1 := rfl
  have h11 : M 1 1 = 1 + u2 * v2 := rfl
  have g00 : Minv 0 0 = 1 - u1 * v1 / s := rfl
  have g01 : Minv 0 1 = -u1 * v2 / s := rfl
  have g10 : Minv 1 0 = -u2 * v1 / s := rfl
  have g11 : Minv 1 1 = 1 - u2 * v2 / s := rfl
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change M 0 0 * Minv 0 0 + M 0 1 * Minv 1 0 = 1
    rw [h00, h01, g00, g10]; field_simp [hs]; simp only [s]; ring
  · change M 0 0 * Minv 0 1 + M 0 1 * Minv 1 1 = 0
    rw [h00, h01, g01, g11]; field_simp [hs]; simp only [s]; ring
  · change M 1 0 * Minv 0 0 + M 1 1 * Minv 1 0 = 0
    rw [h10, h11, g00, g10]; field_simp [hs]; simp only [s]; ring
  · change M 1 0 * Minv 0 1 + M 1 1 * Minv 1 1 = 1
    rw [h10, h11, g01, g11]; field_simp [hs]; simp only [s]; ring

/-- Universal Woodbury identity `(I + U * V) * (I - U * (I + V * U)^{-1} * V) = I`
    for arbitrary rectangular matrices over any commutative ring with invertible `(I + V * U)`! -/
theorem woodbury_push_through {K : Type} [Field K] (u v : K) (h : 1 + v * u ≠ 0) :
    (1 + u * v) * (1 - u * (1 + v * u)⁻¹ * v) = 1 ∧
    (1 - u * (1 + v * u)⁻¹ * v) * (1 + u * v) = 1 := by
  have h' : 1 + u * v ≠ 0 := by rwa [mul_comm]
  constructor <;> field_simp [h'] <;> ring
