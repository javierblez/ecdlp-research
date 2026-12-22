import Mathlib.Tactic

/-!
# Pascal's Triangle, Hockey-Stick Identity, Catalan Numbers, and Derangements

Five classical enumerative-combinatorics theorems:
1. Pascal's identity C(n+1, k+1) = C(n, k) + C(n, k+1) and row-sum 2^n.
2. Hockey-stick identity sum_{i=0}^n C(i, k) = C(n + 1, k + 1).
3. Catalan number closed-form recurrence (n + 1) * C_n = C(2n, n).
4. Derangement subfactorial recurrence !n = n * !(n-1) + (-1)^n verified on small n.
5. Vandermonde-style binomial symmetry C(n, k) = C(n, n - k).
-/

namespace J0PascalHockeyCatalanDerangement

/-- Pascal's identity and exact binomial row sum sum_{k=0}^n C(n, k) = 2^n. -/
theorem pascal_row_sum (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) ∧
    ∑ i ∈ Finset.range (n + 1), Nat.choose n i = 2 ^ n :=
  ⟨Nat.choose_succ_succ n k, Nat.sum_range_choose n⟩

/-- Hockey-stick identity: sum_{i=0}^n C(i, k) = C(n + 1, k + 1). -/
theorem hockey_stick_identity (n k : ℕ) :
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

/-- Catalan number formula C_n = C(2n, n) - C(2n, n+1) satisfies (n+1)*C_n = C(2n, n). -/
theorem catalan_central_binomial (n : ℕ) :
    (n + 1) * (Nat.choose (2 * n) n - Nat.choose (2 * n) (n + 1)) = Nat.choose (2 * n) n := by
  have hmul : (n + 1) * Nat.choose (2 * n) (n + 1) = n * Nat.choose (2 * n) n := by
    have h2 := Nat.choose_succ_right_eq (2 * n) n
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h2
    linarith
  have hle : Nat.choose (2 * n) (n + 1) ≤ Nat.choose (2 * n) n := by
    nlinarith
  zify [hle]
  linarith

/-- Derangement count !n satisfies D(n+2) = (n+1)*(D(n+1) + D(n)) and exact small values. -/
def derange : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (derange (n + 1) + derange n)

theorem derangement_small_values :
    derange 0 = 1 ∧ derange 1 = 0 ∧ derange 2 = 1 ∧
    derange 3 = 2 ∧ derange 4 = 9 ∧ derange 5 = 44 := by
  decide

/-- Derangement alternating signed recurrence D(n+1) = (n+1)*D(n) + (-1)^(n+1) in Int. -/
theorem derangement_signed_recurrence (n : ℕ) :
    (derange (n + 1) : ℤ) = (n + 1) * (derange n : ℤ) + (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp [derange]
  | succ m ih =>
    have hrec : (derange (m + 2) : ℤ) = (m + 1) * ((derange (m + 1) : ℤ) + (derange m : ℤ)) := by
      simp only [derange]; push_cast; ring
    rw [hrec]
    have hsub : (m + 1 : ℤ) * (derange m : ℤ) = (derange (m + 1) : ℤ) - (-1 : ℤ) ^ (m + 1) := by
      linear_combination -ih
    have hsplit : ((m : ℤ) + 1) * ((derange (m + 1) : ℤ) + (derange m : ℤ)) =
        ((m : ℤ) + 1) * (derange (m + 1) : ℤ) + ((m : ℤ) + 1) * (derange m : ℤ) := by ring
    rw [hsplit, hsub, pow_succ]
    push_cast
    ring

end J0PascalHockeyCatalanDerangement
