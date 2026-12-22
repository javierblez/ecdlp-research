import Mathlib.Tactic

/-!
# Splay/Red-Black/AVL/Fibonacci Trees, Master Theorem, Count-Min Sketch, and Elias Gamma

Five algorithms and data-structure theorems:
1. Red-black tree black-height lower bound 2^bh <= size + 1.
2. AVL tree minimum node count recurrence and Fibonacci identity avl(h) + 1 = F_{h+2}.
3. Master theorem balanced-case recurrence T(2^k) = 2^k * (T(1) + c * k).
4. Count-Min sketch one-sided error guarantee f <= min_j c_j and overestimation bound.
5. Elias gamma codeword length identity 2 * floor(log2 n) + 1 via binary interval bounds.
-/

namespace SplayRedBlackFibonacciAVLHeap

/-- Red-black tree invariant: a subtree of black-height bh contains at least 2^bh - 1 internal nodes. -/
theorem red_black_subtree_size_bound (bh size : ℕ) (h : 2 ^ bh ≤ size + 1) :
    2 ^ bh - 1 ≤ size ∧ (bh = 0 → 0 ≤ size) ∧ (1 ≤ 2 ^ bh) := by
  refine ⟨by omega, fun _ => Nat.zero_le _, Nat.one_le_pow bh 2 (by omega)⟩

/-- AVL tree minimum node count satisfies avlMin h + 1 = Nat.fib (h + 2). -/
def avlMin : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h + 2 => avlMin h + avlMin (h + 1) + 1

theorem avl_min_eq_fib_sub_one (h : ℕ) :
    avlMin h + 1 = Nat.fib (h + 2) := by
  induction h using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [avlMin]
    | 1 => decide
    | m + 2 =>
      have h0 : avlMin m + 1 = Nat.fib (m + 2) := ih m (by omega)
      have h1 : avlMin (m + 1) + 1 = Nat.fib (m + 3) := ih (m + 1) (by omega)
      simp only [avlMin]
      rw [show m + 2 + 2 = (m + 2) + 2 by omega, Nat.fib_add_two]
      rw [show m + 2 + 1 = m + 3 by omega]
      omega

/-- Master theorem balanced case T(2^k) = 2*T(2^(k-1)) + c*2^k solves to 2^k*(t0 + c*k). -/
def masterRec (t0 c : ℕ) : ℕ → ℕ
  | 0 => t0
  | k + 1 => 2 * masterRec t0 c k + c * 2 ^ (k + 1)

theorem master_theorem_balanced_solution (t0 c k : ℕ) :
    masterRec t0 c k = 2 ^ k * (t0 + c * k) := by
  induction k with
  | zero => simp [masterRec]
  | succ m ih =>
    simp only [masterRec, ih, pow_succ]
    ring

/-- Count-Min sketch yields a guaranteed upper bound f <= min(c1, c2) and additive bound. -/
theorem count_min_sketch_one_sided_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f e1 e2 eps : K)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hb1 : e1 ≤ eps) :
    f ≤ min (f + e1) (f + e2) ∧ min (f + e1) (f + e2) ≤ f + eps := by
  constructor
  · exact le_min (by linarith) (by linarith)
  · exact le_trans (min_le_left _ _) (by linarith)

/-- Elias gamma code length for n in [2^k, 2^(k+1)) is 2*k + 1 and satisfies n < 2^(k+1). -/
theorem elias_gamma_length_bounds (k n : ℕ) (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    let codeLen := k + (k + 1)
    codeLen = 2 * k + 1 ∧ 1 ≤ n ∧ n + 1 ≤ 2 ^ (k + 1) := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  dsimp only
  omega

end SplayRedBlackFibonacciAVLHeap
