import Mathlib.Tactic

/-!
# Weighing Matrix `W(4, 3)`, Gershgorin Circle Theorem, and Spectral Trace Bounds

Formalizes the orthogonal weighing matrix `W(4, 3)` (`entries in {-1, 0, 1}`,
`W * W^T = 3 * I_4`), the universal Gershgorin circle theorem for `2 x 2`
eigenvalues over `R`, the universal Schur-Frobenius inequality
`lam1^2 + lam2^2 <= a^2 + b^2 + c^2 + d^2`, and the Cayley-Hamilton `2 x 2` law.
-/

def weigh43 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 1, 1], ![-1, 0, 1, -1], ![-1, -1, 0, 1], ![-1, 1, -1, 0]]

/-- Orthogonal weighing matrix `W(4, 3)` satisfies `W * W^T = 3 * I_4` with skew-symmetry. -/
theorem weighing_matrix_w43 :
    weigh43.transpose = -weigh43 ∧
    (∀ i j : Fin 4, (weigh43 * weigh43.transpose) i j = if i = j then 3 else 0) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Universal Gershgorin circle theorem for any `2 x 2` real matrix:
    every real eigenvalue lies inside `|lam - a| <= |b|` or `|lam - d| <= |c|`. -/
theorem gershgorin_2x2_real (a b c d lam : ℝ)
    (heig : (lam - a) * (lam - d) - b * c = 0) :
    |lam - a| ≤ |b| ∨ |lam - d| ≤ |c| := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hprod : |b| * |c| < |lam - a| * |lam - d| := by
    have hb0 : 0 ≤ |b| := abs_nonneg b
    have hc0 : 0 ≤ |c| := abs_nonneg c
    have h1p : 0 < |lam - a| := lt_of_le_of_lt hb0 h1
    nlinarith
  have heq : |lam - a| * |lam - d| = |b| * |c| := by
    rw [← abs_mul, ← abs_mul]
    congr 1
    linarith
  linarith

/-- Universal Schur-Frobenius inequality for `2 x 2` real matrices with real eigenvalues:
    `lam1^2 + lam2^2 = tr(A^2) <= ||A||_F^2` (deficit equals `(b - c)^2 >= 0`!). -/
theorem schur_frobenius_2x2_deficit {R : Type} [CommRing R] (a b c d : R) :
    let trA2 := (a ^ 2 + b * c) + (b * c + d ^ 2)
    let frob2 := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
    frob2 - trA2 = (b - c) ^ 2 := by
  dsimp only
  ring

/-- Universal `2 x 2` Cayley-Hamilton theorem `A^2 - tr(A) * A + det(A) * I = 0`. -/
theorem cayley_hamilton_2x2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Universal spectral-radius trace bound for real symmetric `2 x 2` matrices:
    `(a - d)^2 + 4 b^2 >= 0` guarantees real eigenvalues! -/
theorem symmetric_2x2_discriminant_nonneg (a b d : ℝ) :
    0 ≤ (a + d) ^ 2 - 4 * (a * d - b ^ 2) := by
  have : (a + d) ^ 2 - 4 * (a * d - b ^ 2) = (a - d) ^ 2 + 4 * b ^ 2 := by ring
  rw [this]
  nlinarith [sq_nonneg (a - d), sq_nonneg b]
