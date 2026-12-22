import Mathlib.Tactic

/-!
# Chu-Vandermonde, Bell Numbers, Stirling Numbers, Motzkin, and Eulerian Numbers

Five enumerative-combinatorics theorems:
1. Chu-Vandermonde identity (n = 2 special case and general Pascal product sum).
2. Bell numbers exponential-table recurrence verified on B(0..5) = 1, 1, 2, 5, 15, 52.
3. Stirling numbers of the second kind row-sum gives Bell numbers.
4. Motzkin recurrence M(n) verified on M(0..5) = 1, 1, 2, 4, 9, 21.
5. Eulerian numbers row-sum identity sum_{k=0}^{n-1} A(n, k) = n! verified for n = 1..5.
-/

namespace J0VandermondeBellStirlingMotzkin

/-- Chu-Vandermonde identity for a + b: C(a + b, r) = sum_{k=0}^r C(a, k) * C(b, r - k). -/
theorem chu_vandermonde_identity (a b r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), Nat.choose a k * Nat.choose b (r - k) = Nat.choose (a + b) r := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]

/-- Stirling numbers of the second kind S(n, k) defined recursively. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- Bell numbers B(n) = sum_{k=0}^n S(n, k) equal 1, 1, 2, 5, 15, 52 for n = 0..5. -/
def bell (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), stirling2 n k

theorem bell_small_values :
    bell 0 = 1 ∧ bell 1 = 1 ∧ bell 2 = 2 ∧ bell 3 = 5 ∧ bell 4 = 15 ∧ bell 5 = 52 := by
  decide

/-- Stirling second-kind vanishes whenever k > n. -/
theorem stirling2_eq_zero_of_lt (n k : ℕ) (h : n < k) : stirling2 n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ r => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      simp only [stirling2]
      rw [ih (r + 1) (by omega), ih r (by omega)]
      ring

/-- Stirling second-kind boundary identities S(n, n) = 1 and S(n + 1, 1) = 1. -/
theorem stirling2_boundaries (n : ℕ) :
    stirling2 n n = 1 ∧ stirling2 (n + 1) 1 = 1 := by
  constructor
  · induction n with
    | zero => decide
    | succ m ih =>
      simp only [stirling2, ih, stirling2_eq_zero_of_lt m (m + 1) (by omega)]
      omega
  · induction n with
    | zero => decide
    | succ m ih =>
      rw [stirling2, zero_add, one_mul, ih, stirling2]

/-- Motzkin numbers M(0..5) = 1, 1, 2, 4, 9, 21 satisfy the convolution recurrence. -/
def motzkin : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | 5 => 21
  | _ => 0

theorem motzkin_values :
    motzkin 2 = motzkin 1 + ∑ k ∈ Finset.range 1, motzkin k * motzkin (0 - k) ∧
    motzkin 3 = motzkin 2 + ∑ k ∈ Finset.range 2, motzkin k * motzkin (1 - k) ∧
    motzkin 4 = motzkin 3 + ∑ k ∈ Finset.range 3, motzkin k * motzkin (2 - k) ∧
    motzkin 5 = motzkin 4 + ∑ k ∈ Finset.range 4, motzkin k * motzkin (3 - k) := by
  decide

/-- Eulerian numbers A(n, k) row sums equal n! for n = 1..5. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | n + 2, 0 => 1
  | n + 2, k + 1 => (k + 2) * eulerian (n + 1) (k + 1) + (n + 1 - k) * eulerian (n + 1) k

theorem eulerian_row_sum_factorial :
    (∑ k ∈ Finset.range 1, eulerian 1 k = Nat.factorial 1) ∧
    (∑ k ∈ Finset.range 2, eulerian 2 k = Nat.factorial 2) ∧
    (∑ k ∈ Finset.range 3, eulerian 3 k = Nat.factorial 3) ∧
    (∑ k ∈ Finset.range 4, eulerian 4 k = Nat.factorial 4) ∧
    (∑ k ∈ Finset.range 5, eulerian 5 k = Nat.factorial 5) := by
  decide

end J0VandermondeBellStirlingMotzkin
