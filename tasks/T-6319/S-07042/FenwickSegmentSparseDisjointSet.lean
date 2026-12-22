import Mathlib.Tactic

/-!
# Fenwick Tree, Segment Tree, Sparse Table, and Disjoint Set (Union-Find)

Five data-structure theorems:
1. Segment tree total node count sum_{k=0}^d 2^k = 2^(d+1) - 1.
2. Sparse table overlapping RMQ idempotence.
3. Union-by-rank size doubling step.
4. Path-compression idempotence on rooted maps.
5. Fenwick tree prefix interval difference.
-/

namespace FenwickSegmentSparseDisjointSet

/-- Perfect binary segment tree of height d has 2^(d+1) - 1 nodes. -/
theorem seg_tree_nodes (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), 2 ^ k = 2 ^ (d + 1) - 1 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
    rw [pow_succ]
    omega

/-- Sparse table RMQ overlapping idempotence. -/
theorem sparse_table_overlap {α : Type*} [LinearOrder α] (a b c : α) :
    min (min a b) (min b c) = min a (min b c) := by
  rw [min_assoc, ← min_assoc b b c, min_self]

/-- Union-by-rank size step: equal-rank trees of size >= 2^r yield size >= 2^(r+1). -/
theorem union_rank_size (r s1 s2 : ℕ) (h1 : 2 ^ r ≤ s1) (h2 : 2 ^ r ≤ s2) :
    2 ^ (r + 1) ≤ s1 + s2 := by
  rw [pow_succ]
  omega

/-- Path compression idempotence for iterated root pointers. -/
theorem path_compress_idem {α : Type*} (f : α → α) (hr : ∀ x, f (f x) = f x)
    (n : ℕ) (hn : 1 ≤ n) (x : α) : f^[n] x = f x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [Function.iterate_succ_apply', ih, hr]

/-- Fenwick prefix difference equals interval sum over [l, r). -/
theorem fenwick_interval_sum {R : Type*} [CommRing R] (f : ℕ → R) (l r : ℕ) (hle : l ≤ r) :
    (∑ k ∈ Finset.range r, f k) - (∑ k ∈ Finset.range l, f k) =
      ∑ k ∈ Finset.Ico l r, f k := by
  linear_combination -(Finset.sum_range_add_sum_Ico f hle)

end FenwickSegmentSparseDisjointSet
