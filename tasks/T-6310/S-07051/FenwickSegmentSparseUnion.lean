import Mathlib.Tactic

/-!
Five data-structure identities:
1. Segment-tree node count for a power-of-two leaf count.
2. Sparse-table RMQ overlap of the two covering blocks.
3. Union-by-rank rank update.
4. Path-compression idempotence.
5. Fenwick prefix difference equals the range sum.
-/

/-- Node count of a perfect segment tree with `2^k` leaves. -/
def segmentNodes : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * segmentNodes k + 1

/-- A perfect segment tree with `2^k` leaves has `2^(k+1) - 1` nodes. -/
theorem segment_tree_count (k : ℕ) : segmentNodes k = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero =>
    simp [segmentNodes]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.succ_le_of_lt (Nat.two_pow_pos _)
    simp [segmentNodes, ih, pow_succ]
    omega

/-- If `2^k ≤ len < 2^(k+1)` and `len = R - L + 1`, the blocks
`[L, L + 2^k)` and `[R + 1 - 2^k, R + 1)` cover `[L, R + 1)`. -/
theorem sparse_table_rmq_overlap (L R k : ℕ) (hLR : L ≤ R)
    (hk : 2 ^ k ≤ R - L + 1) (hk2 : R - L + 1 < 2 ^ (k + 1)) :
    R + 1 - 2 ^ k ≤ L + 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, Nat.mul_comm]
  have := hk
  omega

/-- Union by rank: the new rank is the larger rank, plus one when the ranks tie. -/
def unionRank (ra rb : ℕ) : ℕ :=
  if ra < rb then rb else if rb < ra then ra else ra + 1

/-- The union-by-rank step matches the max-rank rule. -/
theorem union_by_rank_step (ra rb : ℕ) :
    unionRank ra rb = max ra rb + if ra = rb then 1 else 0 := by
  unfold unionRank
  split_ifs <;> omega

/-- Redirect every node of `path` to `root`. -/
def compressPath (parent : ℕ → ℕ) (root : ℕ) (path : List ℕ) : ℕ → ℕ :=
  fun y => if y ∈ path then root else parent y

/-- Compressing the same path a second time does not change the parent map. -/
theorem path_compression_idempotent (parent : ℕ → ℕ) (root : ℕ) (path : List ℕ) :
    compressPath (compressPath parent root path) root path =
      compressPath parent root path := by
  funext y
  by_cases hy : y ∈ path <;> simp [compressPath, hy]

/-- Prefix sums of a sequence, with `prefixSum a 0 = 0`. -/
def prefixSum (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => prefixSum a n + a (n + 1)

/-- Sum of `a` on the inclusive range `[l, r]`, and `0` when `r < l`. -/
def rangeSum (a : ℕ → ℤ) (l r : ℕ) : ℤ :=
  if l ≤ r then prefixSum a r - prefixSum a (l - 1) else 0

/-- A Fenwick range query is the difference of two prefix sums. -/
theorem fenwick_prefix_diff (a : ℕ → ℤ) (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) :
    rangeSum a l r = prefixSum a r - prefixSum a (l - 1) := by
  have := hl
  simp [rangeSum, hlr]
