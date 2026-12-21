import Mathlib.Tactic

/-!
# Euler-Maclaurin Summation Formulas for Power Sums

Formalizes exact Euler-Maclaurin polynomial summation formulas (with exact
Bernoulli boundary terms B_1^+ = 1/2, B_2 = 1/6, B_4 = -1/30) universally for
all n in N over any characteristic-zero field, for powers m = 1, 2, 3, 4, and 5.
-/

namespace EulerMaclaurinStieltjes

/-- Euler-Maclaurin exact summation for m = 1: sum_{k=1}^n k = n^2/2 + n/2. -/
theorem euler_maclaurin_pow1 {F : Type} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : F) =
      (n : F) ^ 2 / 2 + (n : F) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Euler-Maclaurin exact summation for m = 2: sum_{k=1}^n k^2 = n^3/3 + n^2/2 + (B_2/2)*2*n. -/
theorem euler_maclaurin_pow2 {F : Type} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : F) ^ 2 =
      (n : F) ^ 3 / 3 + (n : F) ^ 2 / 2 + (n : F) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Euler-Maclaurin exact summation for m = 3: sum_{k=1}^n k^3 = n^4/4 + n^3/2 + n^2/4. -/
theorem euler_maclaurin_pow3 {F : Type} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : F) ^ 3 =
      (n : F) ^ 4 / 4 + (n : F) ^ 3 / 2 + (n : F) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Euler-Maclaurin exact summation for m = 4 with B_2 = 1/6 and B_4 = -1/30 boundary terms. -/
theorem euler_maclaurin_pow4 {F : Type} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : F) ^ 4 =
      (n : F) ^ 5 / 5 + (n : F) ^ 4 / 2 + (n : F) ^ 3 / 3 - (n : F) / 30 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Euler-Maclaurin exact summation for m = 5 with B_2 = 1/6 and B_4 = -1/30 boundary terms. -/
theorem euler_maclaurin_pow5 {F : Type} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : F) ^ 5 =
      (n : F) ^ 6 / 6 + (n : F) ^ 5 / 2 + 5 * (n : F) ^ 4 / 12 - (n : F) ^ 2 / 12 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end EulerMaclaurinStieltjes
