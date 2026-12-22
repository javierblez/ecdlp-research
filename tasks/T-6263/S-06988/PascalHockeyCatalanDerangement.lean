import Mathlib.Tactic

/-!
# Pascal's Triangle, Hockey-Stick Identity, Catalan Formula, and Derangements

Five classical enumerative-combinatorics theorems:
1. Pascal's recurrence and binomial row sum 2^n.
2. Hockey-stick identity sum_{i=0}^n C(i, k) = C(n+1, k+1).
3. Catalan formula (n+1) * (C(2n,n) - C(2n,n+1)) = C(2n,n).
4. Derangement small values D(0..5) = 1, 0, 1, 2, 9, 44.
5. Derangement signed recurrence D(n+1) = (n+1)*D(n) + (-1)^(n+1).
-/

namespace PascalHockeyCatalanDerangement

/-- Pascal identity and exact row sum 2^n. -/
theorem pascal_row_sum (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) ∧
    ∑ i ∈ Finset.range (n + 1), Nat.choose n i = 2 ^ n :=
  ⟨Nat.choose_succ_succ n k, Nat.sum_range_choose n⟩

/-- Hockey-stick identity. -/
theorem hockey_stick (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose i k = Nat.choose (n + 1) (k + 1) := by
  induction n with
  | zero =>
    simp
    cases k with
    | zero => simp
    | succ r => exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    exact (Nat.choose_succ_succ (m + 1) k).symm

/-- Catalan identity (n+1) * (C(2n, n) - C(2n, n+1)) = C(2n, n). -/
theorem catalan_diff_formula (n : ℕ) :
    (n + 1) * (Nat.choose (2 * n) n - Nat.choose (2 * n) (n + 1)) = Nat.choose (2 * n) n := by
  have hmul : (n + 1) * Nat.choose (2 * n) (n + 1) = n * Nat.choose (2 * n) n := by
    have h2 := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at h2
    linarith
  have hle : Nat.choose (2 * n) (n + 1) ≤ Nat.choose (2 * n) n := by nlinarith
  zify [hle]
  linarith

/-- Derangement recurrence and exact values for n = 0..5. -/
def dCount : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (dCount (n + 1) + dCount n)

theorem derangement_values :
    dCount 0 = 1 ∧ dCount 1 = 0 ∧ dCount 2 = 1 ∧
    dCount 3 = 2 ∧ dCount 4 = 9 ∧ dCount 5 = 44 := by
  decide

/-- Signed derangement recurrence D(n+1) = (n+1)*D(n) + (-1)^(n+1). -/
theorem derangement_signed (n : ℕ) :
    (dCount (n + 1) : ℤ) = (n + 1) * (dCount n : ℤ) + (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp [dCount]
  | succ m ih =>
    have hrec : (dCount (m + 2) : ℤ) = (m + 1) * ((dCount (m + 1) : ℤ) + (dCount m : ℤ)) := by
      simp only [dCount]; push_cast; ring
    rw [hrec]
    have hsub : (m + 1 : ℤ) * (dCount m : ℤ) = (dCount (m + 1) : ℤ) - (-1 : ℤ) ^ (m + 1) := by
      linear_combination -ih
    have hsplit : ((m : ℤ) + 1) * ((dCount (m + 1) : ℤ) + (dCount m : ℤ)) =
        ((m : ℤ) + 1) * (dCount (m + 1) : ℤ) + ((m : ℤ) + 1) * (dCount m : ℤ) := by ring
    rw [hsplit, hsub, pow_succ]
    push_cast
    ring

end PascalHockeyCatalanDerangement
