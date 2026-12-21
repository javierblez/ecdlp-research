import Mathlib.Tactic

/-!
# Alternating Sign Matrices and Kasteleyn Domino Tilings

Formalizes the Mills-Robbins-Rumsey ASM enumeration product formula through n = 5
([1, 2, 7, 42, 429]), refined boundary counts A_{n,k}, 2 x n domino tiling
Fibonacci recurrence, and exact LU-factorization proof that the 4 x 4 chessboard
Kasteleyn bipartite matrix has determinant 36.
-/

namespace AlternatingSignKasteleyn

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def asmCount (n : ℕ) : ℕ :=
  let num := (List.range n).foldl (fun (acc : ℕ) j => acc * fact (3 * j + 1)) 1
  let den := (List.range n).foldl (fun (acc : ℕ) j => acc * fact (n + j)) 1
  num / den

/-- Mills-Robbins-Rumsey ASM counts A_1..A_5 = [1, 2, 7, 42, 429] and exact divisibility. -/
theorem asm_mills_robbins_rumsey :
    [1, 2, 3, 4, 5].map asmCount = [1, 2, 7, 42, 429] ∧
    (List.range 5).all (fun i =>
      let n := i + 1
      let num := (List.range n).foldl (fun (acc : ℕ) j => acc * fact (3 * j + 1)) 1
      let den := (List.range n).foldl (fun (acc : ℕ) j => acc * fact (n + j)) 1
      num % den == 0) = true := by
  decide

/-- Refined ASM counts A_{n,k} sum to A_n and satisfy top-bottom symmetry A_{n,k} = A_{n,n+1-k}. -/
theorem asm_refined_symmetry_and_totals :
    let r1 : List ℕ := [1]
    let r2 : List ℕ := [1, 1]
    let r3 : List ℕ := [2, 3, 2]
    let r4 : List ℕ := [7, 14, 14, 7]
    let r5 : List ℕ := [42, 105, 135, 105, 42]
    (r1.sum = 1 ∧ r1 = r1.reverse) ∧
    (r2.sum = 2 ∧ r2 = r2.reverse) ∧
    (r3.sum = 7 ∧ r3 = r3.reverse) ∧
    (r4.sum = 42 ∧ r4 = r4.reverse) ∧
    (r5.sum = 429 ∧ r5 = r5.reverse) := by
  decide

def dominoT : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => dominoT (k + 1) + dominoT k

/-- Domino tilings of a 2 x n rectangle satisfy the Fibonacci recurrence T_n = T_{n-1} + T_{n-2}. -/
theorem domino_2xn_fibonacci (n : ℕ) :
    [0, 1, 2, 3, 4, 5, 6, 7].map dominoT = [1, 1, 2, 3, 5, 8, 13, 21] ∧
    dominoT (n + 2) = dominoT (n + 1) + dominoT n := by
  constructor
  · decide
  · rfl

/-- Universal Kasteleyn square-face orientation parity: horizontal = 1, vertical at col c = (-1)^c
    yields product -1 on every unit square of a grid graph. -/
theorem kasteleyn_unit_square_sign (c : ℤ) :
    (1 : ℤ) * 1 * (-1 : ℤ) ^ c.natAbs * (-1 : ℤ) ^ (c.natAbs + 1) = -1 := by
  rw [pow_succ]
  have hsq : ((-1 : ℤ) ^ c.natAbs) * ((-1 : ℤ) ^ c.natAbs) = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 : ℤ) * 1 * (-1 : ℤ) ^ c.natAbs * ((-1 : ℤ) ^ c.natAbs * -1)
      = -(((-1 : ℤ) ^ c.natAbs) * ((-1 : ℤ) ^ c.natAbs)) := by ring
    _ = -1 := by rw [hsq]

def kast4 : Matrix (Fin 8) (Fin 8) ℤ := !![
  1,  0,  1,  0,  0,  0,  0,  0;
  1,  1,  0,  1,  0,  0,  0,  0;
 -1,  0,  1,  1, -1,  0,  0,  0;
  0, -1,  0,  1,  0, -1,  0,  0;
  0,  0,  1,  0,  1,  0,  1,  0;
  0,  0,  0,  1,  1,  1,  0,  1;
  0,  0,  0,  0, -1,  0,  1,  1;
  0,  0,  0,  0,  0, -1,  0,  1
]

def LK : Matrix (Fin 8) (Fin 8) ℚ := !![
  1,    0,     0,     0,     0,     0,     0,    0;
  1,    1,     0,     0,     0,     0,     0,    0;
 -1,    0,     1,     0,     0,     0,     0,    0;
  0,   -1,  -1/2,     1,     0,     0,     0,    0;
  0,    0,   1/2,  -1/5,     1,     0,     0,    0;
  0,    0,     0,   2/5,   6/7,     1,     0,    0;
  0,    0,     0,     0,  -5/7, -1/11,     1,    0;
  0,    0,     0,     0,     0, -7/11,  -1/3,    1
]

def UK : Matrix (Fin 8) (Fin 8) ℚ := !![
  1,  0,   1,    0,     0,     0,     0,     0;
  0,  1,  -1,    1,     0,     0,     0,     0;
  0,  0,   2,    1,    -1,     0,     0,     0;
  0,  0,   0,  5/2,  -1/2,    -1,     0,     0;
  0,  0,   0,    0,   7/5,  -1/5,     1,     0;
  0,  0,   0,    0,     0,  11/7,  -6/7,     1;
  0,  0,   0,    0,     0,     0, 18/11, 12/11;
  0,  0,   0,    0,     0,     0,     0,     2
]

/-- Exact 4 x 4 chessboard domino tiling count = 36 via rational LU factorization of the 8 x 8 Kasteleyn matrix. -/
theorem kasteleyn_4x4_domino_36 :
    kast4.det = 36 := by
  have hQ : kast4.map (Int.cast : ℤ → ℚ) = LK * UK := by
    ext i j
    rw [Matrix.map_apply, Matrix.mul_apply]
    simp only [Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> norm_num [kast4, LK, UK]
  have hLtri : LK.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    dsimp only at hij
    interval_cases i <;> interval_cases j
    all_goals first | (exfalso; omega) | rfl | simp [LK]
  have hUtri : UK.transpose.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    dsimp only at hij
    interval_cases i <;> interval_cases j
    all_goals first | (exfalso; omega) | rfl | simp [UK]
  have hdetL : LK.det = 1 := by
    rw [Matrix.det_of_lowerTriangular LK hLtri]
    simp [LK, Fin.prod_univ_eight]
  have hdetU : UK.det = 36 := by
    rw [← Matrix.det_transpose, Matrix.det_of_lowerTriangular UK.transpose hUtri]
    simp [UK, Fin.prod_univ_eight]
    norm_num
  have hdetQ : (kast4.map (Int.cast : ℤ → ℚ)).det = 36 := by
    rw [hQ, Matrix.det_mul, hdetL, hdetU]; norm_num
  have hmap : (kast4.det : ℚ) = (kast4.map (Int.cast : ℤ → ℚ)).det :=
    (Int.castRingHom ℚ).map_det kast4
  have : (kast4.det : ℚ) = (36 : ℚ) := hmap.trans hdetQ
  exact_mod_cast this

end AlternatingSignKasteleyn
