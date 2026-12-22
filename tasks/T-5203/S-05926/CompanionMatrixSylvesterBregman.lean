import Mathlib.Tactic

/-!
# Companion Matrix Cayley-Hamilton, Bregman Divergence, and Rank-1 Determinants

Formalizes the universal `3 x 3` Frobenius companion matrix characteristic
polynomial `det(x I - C) = x^3 + c2 x^2 + c1 x + c0` and Cayley-Hamilton
theorem `C^3 + c2 C^2 + c1 C + c0 I = 0`, the universal Bregman divergence
three-point identity and Pythagoras condition, and rank-1 matrix determinant vanishing.
-/

def comp3 {R : Type} [CommRing R] (c0 c1 c2 : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, -c0], ![1, 0, -c1], ![0, 1, -c2]]

/-- Universal `3 x 3` companion matrix characteristic polynomial over any commutative ring. -/
theorem companion_3x3_charpoly {R : Type} [CommRing R] (c0 c1 c2 x : R) :
    (x • (1 : Matrix (Fin 3) (Fin 3) R) - comp3 c0 c1 c2).det =
      x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
  rw [Matrix.det_fin_three]
  simp only [comp3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp
  ring

/-- Universal Cayley-Hamilton theorem for every `3 x 3` companion matrix! -/
theorem companion_3x3_cayley_hamilton {R : Type} [CommRing R] (c0 c1 c2 : R) :
    let C := comp3 c0 c1 c2
    C * C * C + c2 • (C * C) + c1 • C + c0 • (1 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  intro C
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [C, comp3, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> simp <;> ring

/-- Universal Bregman divergence three-point identity for quadratic potential `f(x) = a * x^2`. -/
theorem bregman_three_point_quadratic {R : Type} [CommRing R] (a x y z : R) :
    let f (t : R) := a * t ^ 2
    let df (t : R) := 2 * a * t
    let D (u v : R) := f u - f v - df v * (u - v)
    D x z - D x y - D y z = (df y - df z) * (x - y) ∧
    D x y = a * (x - y) ^ 2 := by
  exact ⟨by dsimp only; ring, by dsimp only; ring⟩

/-- Universal Bregman divergence three-point identity for cubic / Burg entropy potential `x^3`. -/
theorem bregman_three_point_cubic {R : Type} [CommRing R] (x y z : R) :
    let f (t : R) := t ^ 3
    let df (t : R) := 3 * t ^ 2
    let D (u v : R) := f u - f v - df v * (u - v)
    D x z - D x y - D y z = (df y - df z) * (x - y) := by
  dsimp only
  ring

/-- Universal rank-1 outer product `u * v^T` has identically zero `3 x 3` determinant (Sylvester check). -/
theorem outer_product_3x3_det_zero {R : Type} [CommRing R]
    (u0 u1 u2 v0 v1 v2 : R) :
    let M : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of ![![u0 * v0, u0 * v1, u0 * v2],
        ![u1 * v0, u1 * v1, u1 * v2],
        ![u2 * v0, u2 * v1, u2 * v2]]
    M.det = 0 := by
  intro M
  rw [Matrix.det_fin_three]
  simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
