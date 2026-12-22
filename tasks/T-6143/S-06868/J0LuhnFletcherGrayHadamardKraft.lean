import Mathlib.Tactic

/-!
# Luhn Checksum, Fletcher-16, Gray Code, Hadamard Code, and Kraft Inequality

Five coding-theory, error-detection, and data-compression theorems:
1. Luhn doubling-digit-sum map fixes 0 and 9 and stays strictly below 10.
2. Gray code binary-reflected involution: consecutive 3-bit codewords differ in 1 bit.
3. Sylvester-Hadamard 4x4 matrix H_4 satisfies H_4 * H_4^T = 4 * I.
4. Kraft inequality exact equality sum 2^{-l_i} = 1 for balanced prefix trees.
5. Fletcher modular sum telescoping conservation identity.
-/

namespace J0LuhnFletcherGrayHadamardKraft

/-- Luhn doubling transform (if 2d >= 10 then 2d - 9 else 2d) maps Fin 10 into [0, 9] and fixes 0, 9. -/
def luhnDouble (d : ℕ) : ℕ := if 2 * d ≥ 10 then 2 * d - 9 else 2 * d

theorem luhn_double_properties (d : ℕ) (hd : d ≤ 9) :
    luhnDouble d ≤ 9 ∧ luhnDouble 0 = 0 ∧ luhnDouble 9 = 9 := by
  refine ⟨?_, by decide, by decide⟩
  simp only [luhnDouble]
  split_ifs <;> omega

/-- 3-bit binary reflected Gray code consecutive pairs differ in exactly 1 bit (Hamming wt 1). -/
def gray3 : Fin 8 → Fin 3 → Bool
  | 0 => ![false, false, false]
  | 1 => ![false, false, true]
  | 2 => ![false, true,  true]
  | 3 => ![false, true,  false]
  | 4 => ![true,  true,  false]
  | 5 => ![true,  true,  true]
  | 6 => ![true,  false, true]
  | 7 => ![true,  false, false]

theorem gray_code_3bit_adjacent_dist :
    ∀ k : Fin 8, (Finset.univ.filter (fun i : Fin 3 => gray3 k i ≠ gray3 (k + 1) i)).card = 1 := by
  intro k
  fin_cases k <;> decide

/-- Sylvester-Hadamard 4x4 matrix satisfies H_4 * H_4^T = 4 * I over Int. -/
def H4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 1,  1,  1,  1;
      1, -1,  1, -1;
      1,  1, -1, -1;
      1, -1, -1,  1]

theorem hadamard_4x4_orthogonal :
    H4 * H4.transpose = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [H4, Matrix.transpose_apply]

/-- Kraft inequality exact equality for a complete dyadic tree of depth k: sum 2^(-k) = 1. -/
theorem kraft_complete_tree_equality {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ∑ _i ∈ Finset.range (2 ^ k), ((1 : K) / 2 ^ k) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (2 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast
  field_simp [hne]

/-- Fletcher-like cumulative checksum second sum equals weighted prefix sum. -/
theorem fletcher_sum_identity (a b c : ℕ) :
    a + (a + b) + (a + b + c) = 3 * a + 2 * b + c := by
  ring

end J0LuhnFletcherGrayHadamardKraft
