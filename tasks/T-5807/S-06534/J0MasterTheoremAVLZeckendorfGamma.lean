import Mathlib.Tactic

/-!
# Master Theorem, Potential Method, AVL Fibonacci Nodes, Zeckendorf, Elias Gamma

Formalizes exact theorems in algorithm analysis, amortized data structures, and
universal integer coding: the balanced merge-sort Master Theorem recurrence,
Tarjan-Sleator amortized potential telescoping, AVL-tree minimum node count
`N(h) + 1 = F_{h+2}`, the Zeckendorf/Fibonacci prefix-sum identity, and the
Elias-gamma codeword Kraft inequality.
-/

/-- Balanced Master Theorem recurrence (`T(2^k) = 2 * T(2^(k-1)) + 2^k`):
    exact closed form `T k = 2^k * (T 0 + k)` for every `k : ℕ`! -/
theorem master_theorem_balanced_closed_form (T : ℕ → ℕ)
    (hrec : ∀ k : ℕ, T (k + 1) = 2 * T k + 2 ^ (k + 1)) (k : ℕ) :
    T k = 2 ^ k * (T 0 + k) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [hrec r, ih, pow_succ]
    ring

/-- Tarjan-Sleator amortized potential-method telescoping:
    given actual costs `c : ℕ → ℤ` and potential `φ : ℕ → ℤ` with
    `φ 0 = 0` and `0 ≤ φ n`, the total actual cost is bounded above by the
    total amortized cost `∑_{i < n} (c i + φ (i + 1) - φ i)`! -/
theorem potential_method_amortized_bound (c φ : ℕ → ℤ) (n : ℕ)
    (h0 : φ 0 = 0) (hnn : 0 ≤ φ n) :
    (∑ i ∈ Finset.range n, c i) ≤ ∑ i ∈ Finset.range n, (c i + (φ (i + 1) - φ i)) := by
  have htele : ∀ m : ℕ, (∑ i ∈ Finset.range m, (φ (i + 1) - φ i)) = φ m - φ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_add_distrib, htele n, h0]
  linarith

/-- AVL height-balanced binary tree minimum node count:
    `avlMin 0 = 0`, `avlMin 1 = 1`, `avlMin (h + 2) = avlMin (h + 1) + avlMin h + 1`
    satisfies `avlMin h + 1 = Nat.fib (h + 2)` for ALL `h : ℕ` (guaranteeing
    logarithmic height)! -/
def avlMin : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h + 2 => avlMin (h + 1) + avlMin h + 1

theorem avl_min_nodes_eq_fib (h : ℕ) : avlMin h + 1 = Nat.fib (h + 2) := by
  induction h using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [avlMin]
      have hfib : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 3) :=
        Nat.fib_add_two (n := m + 2)
      change avlMin (m + 1) + 1 = Nat.fib (m + 3) at h1
      omega

/-- Fibonacci prefix-sum identity underlying Zeckendorf / Fibonacci coding:
    `∑_{i < n} Nat.fib (i + 1) = Nat.fib (n + 2) - 1` for every `n : ℕ`. -/
theorem fibonacci_coding_prefix_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, Nat.fib (i + 1)) + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => decide
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hfib : Nat.fib (r + 1 + 2) = Nat.fib (r + 1) + Nat.fib (r + 2) :=
      Nat.fib_add_two (n := r + 1)
    omega

/-- Elias-gamma universal prefix-code Kraft sum:
    grouping integers `[2^k, 2^(k+1) - 1]` (each of length `2 * k + 1`, `2^k` codes)
    gives exact geometric Kraft sum `∑_{k < m} 2^k / 2^(2k + 1) = 1 - 1 / 2^m < 1`! -/
theorem elias_gamma_kraft_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, ((2 : ℚ) ^ k / (2 : ℚ) ^ (2 * k + 1))) = 1 - (1 / 2 : ℚ) ^ m ∧
    (∑ k ∈ Finset.range m, ((2 : ℚ) ^ k / (2 : ℚ) ^ (2 * k + 1))) < 1 := by
  have heq : (∑ k ∈ Finset.range m, ((2 : ℚ) ^ k / (2 : ℚ) ^ (2 * k + 1))) =
      1 - (1 / 2 : ℚ) ^ m := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (2 : ℚ) ^ r / (2 : ℚ) ^ (2 * r + 1) = (1 / 2 : ℚ) ^ (r + 1) := by
        rw [one_div, inv_pow, show 2 * r + 1 = r + (r + 1) by omega, pow_add]
        field_simp
      rw [hterm, pow_succ]
      ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ m := by positivity
  linarith
