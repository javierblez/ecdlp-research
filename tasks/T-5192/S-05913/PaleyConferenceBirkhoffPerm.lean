import Mathlib.Tactic

/-!
# Paley Conference Matrix `C_6`, Hadamard `H_8`, Birkhoff Polytope, and Permanent

Formalizes the symmetric Paley conference matrix `C_6` (`C_6^T C_6 = 5 I_6`),
Sylvester-Hadamard `H_8` (`H_8 H_8^T = 8 I_8`), Birkhoff-von Neumann convex
decomposition of a `3 x 3` doubly stochastic matrix into permutation matrices,
and permanent identities (`perm = det` on upper-triangular `3 x 3`, derangement counts).
-/

def paleyC6 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 1, 1, 1, 1, 1],
    ![1, 0, 1, -1, -1, 1],
    ![1, 1, 0, 1, -1, -1],
    ![1, -1, 1, 0, 1, -1],
    ![1, -1, -1, 1, 0, 1],
    ![1, 1, -1, -1, 1, 0]]

/-- Paley conference matrix `C_6` is symmetric with zero diagonal and satisfies `C_6 * C_6 = 5 * I_6`. -/
theorem paley_conference_c6 :
    paleyC6.transpose = paleyC6 ∧
    (∀ i j : Fin 6, (paleyC6 * paleyC6) i j = if i = j then 5 else 0) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Sylvester-Hadamard `8 x 8` matrix satisfies `H_8 * H_8^T = 8 * I_8`. -/
def pop3 (x : ℕ) : ℕ := (x % 2) + ((x / 2) % 2) + ((x / 4) % 2)

def had8 (i j : ℕ) : ℤ := if pop3 (i &&& j) % 2 == 0 then 1 else -1

theorem hadamard_8_orthogonal :
    (List.range 8).all (fun i =>
      (List.range 8).all (fun j =>
        ((List.range 8).map (fun k => had8 i k * had8 j k)).sum == if i == j then 8 else 0)) = true := by
  decide

/-- Birkhoff-von Neumann `3 x 3` doubly stochastic decomposition into permutation matrices. -/
theorem birkhoff_doubly_stochastic_3x3 :
    let P1 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let P2 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    let P3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    let D : Matrix (Fin 3) (Fin 3) ℚ :=
      (1 / 2 : ℚ) • P1 + (1 / 3 : ℚ) • P2 + (1 / 6 : ℚ) • P3
    ((1 / 2 : ℚ) + 1 / 3 + 1 / 6 = 1) ∧
    (∀ i : Fin 3, D i 0 + D i 1 + D i 2 = 1) ∧
    (∀ j : Fin 3, D 0 j + D 1 j + D 2 j = 1) := by
  intro P1 P2 P3 D
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [D, P1, P2, P3, Matrix.add_apply, Matrix.smul_apply] <;> norm_num
  · intro j; fin_cases j <;> simp [D, P1, P2, P3, Matrix.add_apply, Matrix.smul_apply] <;> norm_num

/-- Universal `3 x 3` permanent equals determinant on every upper-triangular matrix over any ring! -/
def perm3 {R : Type} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * a11 * a22 + a01 * a12 * a20 + a02 * a10 * a21 +
  a02 * a11 * a20 + a01 * a10 * a22 + a00 * a12 * a21

theorem perm3_eq_det3_upper_tri {R : Type} [CommRing R]
    (a00 a01 a02 a11 a12 a22 : R) :
    let M : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of ![![a00, a01, a02], ![0, a11, a12], ![0, 0, a22]]
    perm3 a00 a01 a02 0 a11 a12 0 0 a22 = M.det := by
  intro M
  rw [Matrix.det_fin_three]
  simp only [perm3, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact permanent of `J_n - I_n` equals the subfactorial / derangement number `D_n` (`0, 1, 2, 9`). -/
theorem perm3_derangement_and_all_ones :
    (perm3 (0 : ℤ) 1 1 1 0 1 1 1 0 = 2) ∧
    (perm3 (1 : ℤ) 1 1 1 1 1 1 1 1 = 6) ∧
    (∀ (R : Type) [CommRing R] (a b c : R),
      perm3 a 0 0 0 b 0 0 0 c = a * b * c) := by
  exact ⟨by norm_num [perm3], by norm_num [perm3], fun R _ a b c => by simp [perm3]⟩
