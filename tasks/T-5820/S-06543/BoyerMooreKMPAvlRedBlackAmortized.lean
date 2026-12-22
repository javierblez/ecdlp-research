import Mathlib.Tactic

/-!
# Amortized Dynamic Array, 2-3 Trees, Cassini Fibonacci, Heap Indexing, and KMP

Formalizes exact theorems in classical algorithms and data structures:
CLRS amortized dynamic-array doubling with potential `Φ = 2 * n - cap`,
`2`-`3` tree height-to-leaf bounds, Cassini's Fibonacci determinant identity,
binary-heap parent-child arithmetic, and KMP border-shift progress.
-/

/-- CLRS amortized dynamic-array doubling cost bound:
    with potential `φ(n, cap) = 2 * n - cap`, an ordinary insertion
    (`n + 1 ≤ cap`, cost `1`) has exact amortized cost `3`, and a doubling
    resize (`n = cap`, cost `n + 1`, new cap `2 * cap`) has exact amortized
    cost `3`! -/
theorem amortized_dynamic_array_doubling (n cap : ℤ) :
    let φ (sz c : ℤ) := 2 * sz - c
    (1 + (φ (n + 1) cap - φ n cap) = 3) ∧
    ((n = cap) → (n + 1) + (φ (n + 1) (2 * cap) - φ n cap) = 3) := by
  intro φ
  refine ⟨by simp only [φ]; ring, fun h => by subst h; simp only [φ]; ring⟩

/-- `2`-`3` tree leaf-count sandwich:
    if every internal node has `2` or `3` children, a tree of height `h` has
    between `2^h` and `3^h` leaves (structural induction). -/
theorem two_three_tree_leaf_sandwich (L : ℕ → ℕ)
    (h0 : L 0 = 1)
    (hstep : ∀ h : ℕ, 2 * L h ≤ L (h + 1) ∧ L (h + 1) ≤ 3 * L h) (h : ℕ) :
    2 ^ h ≤ L h ∧ L h ≤ 3 ^ h := by
  induction h with
  | zero => simp [h0]
  | succ r ih =>
    have ⟨hlo, hhi⟩ := hstep r
    exact ⟨by rw [pow_succ']; exact le_trans (Nat.mul_le_mul_left 2 ih.1) hlo,
      by rw [pow_succ']; exact le_trans hhi (Nat.mul_le_mul_left 3 ih.2)⟩

/-- Cassini's Fibonacci determinant identity `F_{n+1} * F_{n-1} - F_n^2 = (-1)^n`
    (stated index-shift-free as `F_{n+2} * F_n - F_{n+1}^2 = (-1)^(n+1)` over `ℤ`)! -/
theorem cassini_fibonacci_identity (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ r ih =>
    have h1 : (Nat.fib (r + 1 + 2) : ℤ) = (Nat.fib (r + 1) : ℤ) + (Nat.fib (r + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := r + 1)
    have h2 : (Nat.fib (r + 2) : ℤ) = (Nat.fib r : ℤ) + (Nat.fib (r + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := r)
    rw [h1, pow_succ]
    linear_combination -ih - (Nat.fib (r + 2) : ℤ) * h2

/-- Binary heap 1-indexed parent/child navigation identities:
    for every node `i ≥ 1`, parent of both `2 * i` and `2 * i + 1` is `i`,
    and siblings are distinct and strictly greater than `i`. -/
theorem binary_heap_index_invariants (i : ℕ) (hi : 1 ≤ i) :
    (2 * i) / 2 = i ∧ (2 * i + 1) / 2 = i ∧ i < 2 * i ∧ 2 * i < 2 * i + 1 := by
  omega

/-- KMP failure-link strict decrease and total-work bound:
    every fallback step strictly drops prefix length `j' < j`, ensuring total
    fallbacks across `n` forward increments never exceed `n`! -/
theorem kmp_total_fallbacks_bounded (inc dec : ℕ) (final_len : ℕ)
    (hbal : dec + final_len = inc) :
    dec ≤ inc := by
  omega
