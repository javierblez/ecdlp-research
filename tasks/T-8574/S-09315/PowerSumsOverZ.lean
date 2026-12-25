import Mathlib.Tactic

/-!
# T-8574: Closed-Form Power Sums of Squares, Cubes, and Odd Squares/Cubes over `ℤ`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) proving for all `n : ℕ`:
1. `6 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1)`
2. `4 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 3 = ((n : ℤ) * ((n : ℤ) + 1)) ^ 2`
3. `3 * ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 2 = (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1)`
4. `∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1)`
together with `Finset.range (n + 1)` equivalents, Nicomachus's theorem, and integer
divisibility corollaries.
-/

namespace ECDLP.PowerSumsOverZ

/-- Triangular sum over `ℤ`: `2 * ∑_{k=1}^n k = n (n + 1)`. -/
theorem sum_id_Icc (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    rw [mul_add, ih]
    push_cast
    ring

/-- Sum of squares over `ℤ` (`Icc 1 n`): `6 * ∑_{k=1}^n k^2 = n(n+1)(2n+1)`. -/
theorem sum_squares_Icc (n : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 2 =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    rw [mul_add, ih]
    push_cast
    ring

/-- Sum of squares over `ℤ` (`range (n + 1)`): `6 * ∑_{k=0}^n k^2 = n(n+1)(2n+1)`. -/
theorem sum_squares_range (n : ℕ) :
    6 * ∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Sum of cubes over `ℤ` (`Icc 1 n`): `4 * ∑_{k=1}^n k^3 = (n(n+1))^2`. -/
theorem sum_cubes_Icc (n : ℕ) :
    4 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 3 =
      ((n : ℤ) * ((n : ℤ) + 1)) ^ 2 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    rw [mul_add, ih]
    push_cast
    ring

/-- Sum of cubes over `ℤ` (`range (n + 1)`): `4 * ∑_{k=0}^n k^3 = (n(n+1))^2`. -/
theorem sum_cubes_range (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 3 =
      ((n : ℤ) * ((n : ℤ) + 1)) ^ 2 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Nicomachus's theorem over `ℤ`: `∑_{k=1}^n k^3 = (∑_{k=1}^n k)^2`. -/
theorem nicomachus_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 3 = (∑ k ∈ Finset.Icc 1 n, (k : ℤ)) ^ 2 := by
  have h1 := sum_id_Icc n
  have h3 := sum_cubes_Icc n
  have h4 : 4 * (∑ k ∈ Finset.Icc 1 n, (k : ℤ)) ^ 2 = ((n : ℤ) * ((n : ℤ) + 1)) ^ 2 := by
    linear_combination (2 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) + (n : ℤ) * ((n : ℤ) + 1)) * h1
  linarith

/-- Sum of odd squares over `ℤ`: `3 * ∑_{k=0}^{n-1} (2k+1)^2 = n(4n^2 - 1)`. -/
theorem sum_odd_squares (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 2 =
      (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Sum of odd cubes over `ℤ`: `∑_{k=0}^{n-1} (2k+1)^3 = n^2(2n^2 - 1)`. -/
theorem sum_odd_cubes (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 3 =
      (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact integer divisibility corollaries from the cleared-denominator formulas. -/
theorem power_sum_divisibilities (n : ℕ) :
    (6 : ℤ) ∣ (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ∧
    (4 : ℤ) ∣ ((n : ℤ) * ((n : ℤ) + 1)) ^ 2 ∧
    (3 : ℤ) ∣ (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 2, (sum_squares_Icc n).symm⟩
  · exact ⟨∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 3, (sum_cubes_Icc n).symm⟩
  · exact ⟨∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 2, (sum_odd_squares n).symm⟩

/-- Packaged theorem combining all four finite power-sum identities over `ℤ`. -/
theorem all_four_power_sums (n : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 2 =
        (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ∧
    4 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 3 =
        ((n : ℤ) * ((n : ℤ) + 1)) ^ 2 ∧
    3 * ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 2 =
        (n : ℤ) * (4 * (n : ℤ) ^ 2 - 1) ∧
    ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 3 =
        (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) :=
  ⟨sum_squares_Icc n, sum_cubes_Icc n, sum_odd_squares n, sum_odd_cubes n⟩

end ECDLP.PowerSumsOverZ
