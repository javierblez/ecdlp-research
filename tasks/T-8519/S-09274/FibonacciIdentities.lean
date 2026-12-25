import Mathlib.Tactic

/-!
# T-8519: Fibonacci Addition Formula, Cassini Identity, and Prefix-Sum Identity over `ℤ`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) defining the integer Fibonacci
sequence `F : ℕ → ℤ` by `F 0 = 0`, `F 1 = 1`, `F (n + 2) = F (n + 1) + F n`,
and proving for all natural-number indices:

1. `fib_add`: `F (m + n + 1) = F (m + 1) * F (n + 1) + F m * F n`
2. `fib_cassini`: `F (k + 2) * F k - F (k + 1) ^ 2 = (-1 : ℤ) ^ (k + 1)`
3. `fib_prefix_sum`: `∑ k ∈ Finset.range n, F k = F (n + 1) - 1`
4. `fib_odd_double`: `F (2 * n + 1) = F (n + 1) ^ 2 + F n ^ 2`
-/

namespace FibonacciZ

/-- Integer Fibonacci sequence `F 0 = 0`, `F 1 = 1`, `F (n + 2) = F (n + 1) + F n`. -/
def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => F (n + 1) + F n

theorem F_zero : F 0 = 0 := rfl
theorem F_one : F 1 = 1 := rfl
theorem F_succ_succ (n : ℕ) : F (n + 2) = F (n + 1) + F n := rfl

/-- **Fibonacci addition formula** over `ℤ`:
`F (m + n + 1) = F (m + 1) * F (n + 1) + F m * F n` for all `m, n : ℕ`. -/
theorem fib_add (m n : ℕ) :
    F (m + n + 1) = F (m + 1) * F (n + 1) + F m * F n := by
  induction n generalizing m with
  | zero =>
    simp [F]
  | succ n ih =>
    have hidx : m + (n + 1) + 1 = (m + 1) + n + 1 := by omega
    rw [hidx, ih (m + 1)]
    have hm : F (m + 1 + 1) = F (m + 1) + F m := F_succ_succ m
    have hn : F (n + 1 + 1) = F (n + 1) + F n := F_succ_succ n
    rw [hm, hn]
    ring

/-- **Cassini identity** over `ℤ`:
`F (k + 2) * F k - F (k + 1) ^ 2 = (-1) ^ (k + 1)` for all `k : ℕ`. -/
theorem fib_cassini (k : ℕ) :
    F (k + 2) * F k - F (k + 1) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
  induction k with
  | zero =>
    simp [F]
  | succ k ih =>
    have hk3 : F (k + 1 + 2) = F (k + 2) + F (k + 1) := F_succ_succ (k + 1)
    have hk2 : F (k + 2) = F (k + 1) + F k := F_succ_succ k
    calc
      F (k + 1 + 2) * F (k + 1) - F (k + 1 + 1) ^ 2
        = (F (k + 2) + F (k + 1)) * F (k + 1) - F (k + 2) ^ 2 := by rw [hk3]
      _ = F (k + 1) ^ 2 - F (k + 2) * (F (k + 2) - F (k + 1)) := by ring
      _ = F (k + 1) ^ 2 - F (k + 2) * F k := by
          have hsub : F (k + 2) - F (k + 1) = F k := by linarith [hk2]
          rw [hsub]
      _ = -(F (k + 2) * F k - F (k + 1) ^ 2) := by ring
      _ = -((-1 : ℤ) ^ (k + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- **Prefix-sum identity** over `ℤ`:
`∑ k ∈ Finset.range n, F k = F (n + 1) - 1` for all `n : ℕ`. -/
theorem fib_prefix_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, F k = F (n + 1) - 1 := by
  induction n with
  | zero =>
    simp [F]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec : F (n + 1 + 1) = F (n + 1) + F n := F_succ_succ n
    linarith

/-- Odd-index doubling corollary `F (2 * n + 1) = F (n + 1) ^ 2 + F n ^ 2`. -/
theorem fib_odd_double (n : ℕ) :
    F (2 * n + 1) = F (n + 1) ^ 2 + F n ^ 2 := by
  have h := fib_add n n
  have hidx : 2 * n + 1 = n + n + 1 := by omega
  rw [hidx, h]
  ring

end FibonacciZ
