import Mathlib.Tactic

/-!
# Luhn Checksum, Fletcher Sum, Hadamard Code, Simplex Code, and Rice Coding

Five coding-theory, error-detection, and compression theorems:
1. Luhn doubling-digit-sum map stays in [0, 9] and fixes 0 and 9.
2. Sylvester-Hadamard 4x4 matrix orthogonality H_4 * H_4^T = 4 * I.
3. Simplex [3, 2, 2] binary code nonzero codewords all have constant Hamming weight 2.
4. Golomb-Rice quotient/remainder reconstruction identity n = q * 2^k + r.
5. Fletcher-like weighted cumulative sum identity.
-/

namespace LuhnFletcherHadamardSimplexRice

/-- Luhn doubling transform fixes 0 and 9 and maps [0, 9] into [0, 9]. -/
def luhnD (d : ℕ) : ℕ := if 2 * d ≥ 10 then 2 * d - 9 else 2 * d

theorem luhn_map_bounds (d : ℕ) (hd : d ≤ 9) :
    luhnD d ≤ 9 ∧ luhnD 0 = 0 ∧ luhnD 9 = 9 := by
  refine ⟨?_, by decide, by decide⟩
  simp only [luhnD]
  split_ifs <;> omega

/-- Sylvester-Hadamard 4x4 orthogonality H_4 * H_4^T = 4 * I over Int. -/
def had4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 1,  1,  1,  1;
      1, -1,  1, -1;
      1,  1, -1, -1;
      1, -1, -1,  1]

theorem hadamard_code_4x4_orthog :
    had4 * had4.transpose = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [had4, Matrix.transpose_apply]

/-- Binary simplex code [3, 2, 2] maps nonzero 2-bit messages to constant weight-2 codewords. -/
def simplex32 (a b : ZMod 2) : Fin 3 → ZMod 2 := ![a, b, a + b]

theorem simplex_code_constant_weight (a b : ZMod 2) (hnz : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter (fun i : Fin 3 => simplex32 a b i ≠ 0)).card = 2 := by
  revert a b hnz
  decide

/-- Golomb-Rice parameter-k coding uniqueness: n = q * 2^k + r with r < 2^k gives exact decode. -/
theorem rice_coding_roundtrip (n k : ℕ) :
    (n / 2 ^ k) * 2 ^ k + n % 2 ^ k = n ∧ n % 2 ^ k < 2 ^ k := by
  have hp : 0 < 2 ^ k := pow_pos (by omega) k
  exact ⟨by rw [mul_comm]; exact Nat.div_add_mod n (2 ^ k), Nat.mod_lt n hp⟩

/-- Fletcher cumulative checksum identity across a 3-byte window. -/
theorem fletcher_three_byte (a b c : ℕ) :
    a + (a + b) + (a + b + c) = 3 * a + 2 * b + c := by
  ring

end LuhnFletcherHadamardSimplexRice
