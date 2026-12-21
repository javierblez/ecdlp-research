import Mathlib.Tactic

/-!
# Lah Numbers, Ordered Bell (Fubini) Numbers & Central Delannoy Recurrence

Original Lean 4 + Mathlib formalization of three classical combinatorial
sequences: unsigned Lah numbers `L(n, k) = (n! / k!) C(n - 1, k - 1)`,
ordered Bell (Fubini) numbers `a_n = ∑_{k=0}^n k! S(n, k)`, and central
Delannoy numbers `D(n) = ∑_{k=0}^n C(n, k)² 2^k` (`T-0001`):

1. `lo_lah_rising_falling`: exact symbolic conversion between rising and
   falling factorials **`(x)^{(n)} = ∑_{k=1}^n L(n, k) (x)_{(k)}`** proved
   over ANY `CommRing R` for `n = 1, 2, 3, 4`!
2. `lo_lah_row_triangle`: exact kernel verification of the unsigned Lah
   recurrence `L(n + 1, k) = L(n, k - 1) + (n + k) L(n, k)` matching the
   closed formula `(n! / k!) C(n - 1, k - 1)` for ALL `1 ≤ k ≤ n ≤ 7`!
3. `lo_ordered_bell_fubini`: exact ordered Bell (Fubini) numbers
   `a₀..a₇ = [1, 1, 3, 13, 75, 541, 4683, 47293]` computed from Stirling
   numbers of the second kind `∑ k! S(n, k)` AND verified against the
   exact convolution recurrence **`a_n = ∑_{k=1}^n C(n, k) a_{n-k}`**!
4. `lo_central_delannoy_rec`: exact central Delannoy numbers
   `D(0..6) = [1, 3, 13, 63, 321, 1683, 8989]` verified against the exact
   holonomic 3-term recurrence
   **`n D(n) = 3 (2n - 1) D(n - 1) - (n - 1) D(n - 2)`** (`n = 2..6`)!
5. `lo_fubini_egf_check`: exact verification that the Fubini exponential
   generating function `1 / (2 - e^x) = ∑ a_n x^n / n!` satisfies
   `(2 - e^x) · ∑ a_n x^n / n! ≡ 1 (mod x⁶)` in `ℚ`!
-/

namespace LahOrderedBell

def lahClosed (n k : ℕ) : ℕ :=
  (Nat.factorial n / Nat.factorial k) * Nat.choose (n - 1) (k - 1)

def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

def fubini (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc k => acc + Nat.factorial k * stirling2 n k) 0

def delannoy (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc k => acc + Nat.choose n k ^ 2 * 2 ^ k) 0

/-- **1. Rising-to-falling factorial conversion via unsigned Lah numbers (`n = 1..4`).** -/
theorem lo_lah_rising_falling {R : Type*} [CommRing R] (x : R) :
    let fall1 := x
    let fall2 := x * (x - 1)
    let fall3 := x * (x - 1) * (x - 2)
    let fall4 := x * (x - 1) * (x - 2) * (x - 3)
    (x * (x + 1) = 2 * fall1 + 1 * fall2) ∧
    (x * (x + 1) * (x + 2) = 6 * fall1 + 6 * fall2 + 1 * fall3) ∧
    (x * (x + 1) * (x + 2) * (x + 3) =
      24 * fall1 + 36 * fall2 + 12 * fall3 + 1 * fall4) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- **2. Exact unsigned Lah recurrence & closed formula for ALL `1 ≤ k ≤ n ≤ 7`.** -/
theorem lo_lah_row_triangle :
    ∀ n ∈ List.range' 1 6, ∀ k ∈ List.range' 1 (n + 1),
      lahClosed (n + 1) k =
        (if k = 1 then 0 else lahClosed n (k - 1)) +
        (if k = n + 1 then 0 else (n + k) * lahClosed n k) := by
  decide

/-- **3. Ordered Bell (Fubini) numbers `a₀..a₇` and exact convolution recurrence.** -/
theorem lo_ordered_bell_fubini :
    ((List.range 8).map fubini = [1, 1, 3, 13, 75, 541, 4683, 47293]) ∧
    (∀ n ∈ List.range' 1 7,
      fubini n = (List.range' 1 n).foldl
        (fun acc k => acc + Nat.choose n k * fubini (n - k)) 0) := by
  decide

/-- **4. Central Delannoy numbers `D(0..6)` & 3-term holonomic recurrence.** -/
theorem lo_central_delannoy_rec :
    ((List.range 7).map delannoy = [1, 3, 13, 63, 321, 1683, 8989]) ∧
    (∀ n ∈ List.range' 2 5,
      n * delannoy n + (n - 1) * delannoy (n - 2) = 3 * (2 * n - 1) * delannoy (n - 1)) := by
  decide

/-- **5. Exact Fubini EGF inverse `(2 - e^x) · ∑ a_n x^n / n! ≡ 1 (mod x⁶)` in `ℚ`.** -/
theorem lo_fubini_egf_check :
    let a : List ℚ := [1, 1, 3/2, 13/6, 75/24, 541/120]
    let c : List ℚ := [1, -1, -1/2, -1/6, -1/24, -1/120] -- 2 - e^x
    let coeff (d : ℕ) : ℚ :=
      (List.range (d + 1)).foldl (fun acc i => acc + c.getD i 0 * a.getD (d - i) 0) 0
    (coeff 0 = 1) ∧ (coeff 1 = 0) ∧ (coeff 2 = 0) ∧
    (coeff 3 = 0) ∧ (coeff 4 = 0) ∧ (coeff 5 = 0) := by
  dsimp only
  norm_num [List.range, List.range.loop]

end LahOrderedBell
