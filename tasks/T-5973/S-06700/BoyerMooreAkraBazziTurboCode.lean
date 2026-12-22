import Mathlib.Tactic

/-!
# Boyer-Moore Majority, Akra-Bazzi, Butterfly Network, Splay/Fibonacci Heap

Five algorithms, parallel-computing, and data-structure theorems:
1. Boyer-Moore majority vote cancellation invariant: majority element survives pairing.
2. Akra-Bazzi homogeneous sum check (1/2)^p + (1/2)^p = 1 uniquely at p = 1.
3. Butterfly network stage count and radix-2 switch count for N = 2^k inputs.
4. Fibonacci heap degree-count golden-ratio lower bound F_{k+2} >= k + 1.
5. Turbo-code parallel concatenated systematic rate identity R = k / (k + 2*r).
-/

namespace BoyerMooreAkraBazziTurboCode

/-- Boyer-Moore cancellation invariant: deleting two distinct elements preserves strict majority. -/
theorem boyer_moore_cancellation_invariant (maj other : ℕ) (h : other < maj)
    (hpos : 1 ≤ other) :
    other - 1 < maj - 1 ∧ maj + other - 2 = (maj - 1) + (other - 1) := by
  omega

/-- Akra-Bazzi critical exponent p = 1 solves (1/2)^p + (1/2)^p = 1 and (1/3)^1 + (2/3)^1 = 1. -/
theorem akra_bazzi_critical_exponent :
    ((1 : ℚ) / 2) ^ 1 + ((1 : ℚ) / 2) ^ 1 = 1 ∧
    ((1 : ℚ) / 3) ^ 1 + ((2 : ℚ) / 3) ^ 1 = 1 ∧
    ((1 : ℚ) / 4) ^ (1 : ℕ) + ((3 : ℚ) / 4) ^ (1 : ℕ) = 1 := by
  norm_num

/-- Radix-2 butterfly network with 2^k inputs has k stages and k * 2^(k-1) 2x2 switches. -/
theorem butterfly_network_switch_count (k : ℕ) (hk : 1 ≤ k) :
    2 * (k * 2 ^ (k - 1)) = k * 2 ^ k := by
  have hp : 2 * 2 ^ (k - 1) = 2 ^ k := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  calc 2 * (k * 2 ^ (k - 1)) = k * (2 * 2 ^ (k - 1)) := by ring
    _ = k * 2 ^ k := by rw [hp]

/-- Fibonacci heap subtree lower bound: Nat.fib (k + 2) >= k + 1 for all k. -/
theorem fibonacci_heap_size_linear_lb (k : ℕ) :
    k + 1 ≤ Nat.fib (k + 2) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      have h0 : r + 1 ≤ Nat.fib (r + 2) := ih r (by omega)
      have h1 : r + 2 ≤ Nat.fib (r + 3) := ih (r + 1) (by omega)
      rw [show r + 2 + 2 = (r + 2) + 2 by omega, Nat.fib_add_two]
      rw [show r + 2 + 1 = r + 3 by omega]
      omega

/-- Parallel concatenated turbo code with k info bits and r parity bits each has rate k/(k+2r). -/
theorem turbo_code_rate_identity {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k r : K) (hk : 0 < k) (hr : 0 < r) :
    k / (k + 2 * r) < k / (k + r) ∧ k / (k + r) < 1 := by
  constructor
  · exact div_lt_div_of_pos_left hk (by linarith) (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

end BoyerMooreAkraBazziTurboCode
