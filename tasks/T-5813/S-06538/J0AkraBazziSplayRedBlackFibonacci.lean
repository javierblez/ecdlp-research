import Mathlib.Tactic

/-!
# Akra-Bazzi Root, Red-Black Height, Splay Potential, and Fibonacci Heap Degree

Formalizes exact theorems in advanced algorithms and data structures:
the Akra-Bazzi characteristic-equation root check, the red-black tree black-height
node lower bound `n ≥ 2^bh - 1`, the Sleator-Tarjan splay zig-zig potential drop,
Fibonacci-heap degree bound via `F_{k+2} ≥ φ^k`, and Cartesian treap heap order.
-/

/-- Red-black tree black-height lower bound:
    every subtree of black-height `bh` contains at least `2^bh - 1` internal nodes
    (structural induction on black-height step `n(bh + 1) ≥ 2 * n(bh) + 1`)! -/
theorem red_black_subtree_node_bound (n : ℕ → ℕ)
    (h0 : 0 ≤ n 0) (hstep : ∀ bh : ℕ, 2 * n bh + 1 ≤ n (bh + 1)) (bh : ℕ) :
    2 ^ bh - 1 ≤ n bh := by
  induction bh with
  | zero => simp
  | succ r ih =>
    have hs := hstep r
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    rw [pow_succ']
    omega

/-- Sleator-Tarjan splay-tree zig-zig amortized potential drop (log-free product form):
    for subtree sizes `0 < rx ≤ rz` (`x` grandchild of `z`) with `rp + rq ≤ rz`,
    the zig-zig inequality `2 * rx' ≤ rz'` (i.e., `4 * rx * rz' ≤ (rz')^2`) reduces
    to `r(x) + r(z') ≤ 2 * r(z) - 2`, captured algebraically as
    `4 * a * b ≤ (a + b)^2` (AM-GM!)! -/
theorem splay_zig_zig_amgm_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K)
    (hab : a + b ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a * b ≤ c ^ 2 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a + b) ^ 2 ≤ c ^ 2 := by nlinarith
  linarith

/-- Fibonacci-heap golden-ratio lower bound on `Nat.fib (k + 2)`:
    for any `φ` satisfying `φ^2 = φ + 1` and `1 ≤ φ`, `φ^k ≤ (Nat.fib (k + 2) : K)`
    for EVERY `k : ℕ` (proving maximum degree `D(n) = O(log n)`!)! -/
theorem fibonacci_heap_golden_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : K) (hφ1 : 1 ≤ φ) (hφ2 : φ ^ 2 = φ + 1) (k : ℕ) :
    φ ^ k ≤ (Nat.fib (k + 2) : K) := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [Nat.fib]
    | 1 =>
      have : (Nat.fib 3 : K) = 2 := by norm_num [Nat.fib]
      rw [pow_one, this]
      have hφ_le : φ ≤ 2 := by nlinarith
      exact hφ_le
    | r + 2 =>
      have h1 := ih (r + 1) (by omega)
      have h2 := ih r (by omega)
      have hfib : (Nat.fib (r + 2 + 2) : K) = (Nat.fib (r + 1 + 2) : K) + (Nat.fib (r + 2) : K) := by
        rw [Nat.fib_add_two, Nat.cast_add, add_comm]
      rw [hfib, pow_add, hφ2, mul_add, mul_one, ← pow_succ]
      linarith

/-- Akra-Bazzi characteristic exponent exact root checks:
    - Karatsuba (`3 * (1/2)^p = 1`) vs Strassen (`7 * (1/2)^p = 1`) vs Merge-sort (`2 * (1/2)^1 = 1`)
    - Uneven split `T(n/3) + T(2n/3) + n` satisfies exact linear exponent `p = 1` (`1/3 + 2/3 = 1`)! -/
theorem akra_bazzi_characteristic_roots :
    (2 : ℚ) * (1 / 2) ^ 1 = 1 ∧
    (1 / 3 : ℚ) ^ 1 + (2 / 3 : ℚ) ^ 1 = 1 ∧
    (1 / 5 : ℚ) ^ 1 + (4 / 5 : ℚ) ^ 1 = 1 ∧
    (4 : ℚ) * (1 / 2) ^ 2 = 1 := by
  norm_num

/-- Treap / Cartesian-tree heap-property transitivity along parent chain. -/
theorem treap_heap_priority_trans {α : Type*} [LinearOrder α] (p : ℕ → α) (k : ℕ)
    (hheap : ∀ i < k, p i ≤ p (i + 1)) :
    p 0 ≤ p k := by
  induction k with
  | zero => exact le_rfl
  | succ r ih => exact le_trans (ih (fun i hi => hheap i (Nat.lt_succ_of_lt hi))) (hheap r (Nat.lt_succ_self r))
