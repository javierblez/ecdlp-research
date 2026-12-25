import Mathlib.Tactic

namespace FourthPowerSumsOverZ

/-- Recursive sum of fourth powers sum_{k=1}^n k^4 over Z. -/
def sumFourth : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumFourth n + ((n + 1 : ℤ)) ^ 4

/-- Recursive sum of odd fourth powers sum_{k=0}^{n-1} (2k + 1)^4 over Z. -/
def sumOddFourth : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumOddFourth n + ((2 * (n : ℤ) + 1)) ^ 4

/-- Exact equivalence between `sumFourth n` and `∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 4`. -/
theorem sumFourth_eq_finset_Icc (n : ℕ) :
    sumFourth n = ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 4 := by
  induction n with
  | zero =>
      simp [sumFourth]
  | succ n ih =>
      rw [sumFourth, ih]
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      push_cast
      ring

/-- Exact equivalence between `sumOddFourth n` and `∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 4`. -/
theorem sumOddFourth_eq_finset_range (n : ℕ) :
    sumOddFourth n = ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 4 := by
  induction n with
  | zero =>
      simp [sumOddFourth]
  | succ n ih =>
      rw [sumOddFourth, Finset.sum_range_succ, ih]

/-- Closed-form fourth-power sum over Z:
30 * sum_{k=1}^n k^4 = n * (n + 1) * (2*n + 1) * (3*n^2 + 3*n - 1). -/
theorem thirty_mul_sumFourth (n : ℕ) :
    30 * sumFourth n =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) *
        (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  induction n with
  | zero =>
      simp [sumFourth]
  | succ n ih =>
      rw [sumFourth, mul_add, ih]
      push_cast
      ring

/-- Finset.Icc form of the fourth-power sum identity over Z. -/
theorem thirty_mul_finset_sumFourth (n : ℕ) :
    30 * (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 4) =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) *
        (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
  rw [← sumFourth_eq_finset_Icc]
  exact thirty_mul_sumFourth n

/-- Closed-form odd fourth-power sum over Z:
15 * sum_{k=0}^{n-1} (2*k + 1)^4 = n * (2*n - 1) * (2*n + 1) * (12*n^2 - 7). -/
theorem fifteen_mul_sumOddFourth (n : ℕ) :
    15 * sumOddFourth n =
      (n : ℤ) * (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) *
        (12 * (n : ℤ) ^ 2 - 7) := by
  induction n with
  | zero =>
      simp [sumOddFourth]
  | succ n ih =>
      rw [sumOddFourth, mul_add, ih]
      push_cast
      ring

/-- Finset.range form of the odd fourth-power sum identity over Z. -/
theorem fifteen_mul_finset_sumOddFourth (n : ℕ) :
    15 * (∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) ^ 4) =
      (n : ℤ) * (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) *
        (12 * (n : ℤ) ^ 2 - 7) := by
  rw [← sumOddFourth_eq_finset_range]
  exact fifteen_mul_sumOddFourth n

/-- Parity-split identity linking even and odd fourth-power sums:
sumFourth (2 * n) = sumOddFourth n + 16 * sumFourth n. -/
theorem sumFourth_two_mul (n : ℕ) :
    sumFourth (2 * n) = sumOddFourth n + 16 * sumFourth n := by
  have h1 := thirty_mul_sumFourth (2 * n)
  have h2 := fifteen_mul_sumOddFourth n
  have h3 := thirty_mul_sumFourth n
  have hcast : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  rw [hcast] at h1
  linarith

/-- Divisibility corollaries over Z: 30 divides n(n+1)(2n+1)(3n^2+3n-1)
and 15 divides n(2n-1)(2n+1)(12n^2-7) for every n in N. -/
theorem divisibility_corollaries (n : ℕ) :
    (30 : ℤ) ∣
      ((n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) *
        (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1)) ∧
    (15 : ℤ) ∣
      ((n : ℤ) * (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) *
        (12 * (n : ℤ) ^ 2 - 7)) := by
  exact ⟨⟨sumFourth n, (thirty_mul_sumFourth n).symm⟩,
    ⟨sumOddFourth n, (fifteen_mul_sumOddFourth n).symm⟩⟩

/-- Rational closed forms over Q for both fourth-power sums. -/
theorem fourth_power_sums_rat (n : ℕ) :
    (sumFourth n : ℚ) =
      ((n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) *
        (3 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1)) / 30 ∧
    (sumOddFourth n : ℚ) =
      ((n : ℚ) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1) *
        (12 * (n : ℚ) ^ 2 - 7)) / 15 := by
  have h1 : (30 : ℚ) * (sumFourth n : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) *
        (3 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) := by
    exact_mod_cast thirty_mul_sumFourth n
  have h2 : (15 : ℚ) * (sumOddFourth n : ℚ) =
      (n : ℚ) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1) *
        (12 * (n : ℚ) ^ 2 - 7) := by
    exact_mod_cast fifteen_mul_sumOddFourth n
  constructor <;> linarith

end FourthPowerSumsOverZ
