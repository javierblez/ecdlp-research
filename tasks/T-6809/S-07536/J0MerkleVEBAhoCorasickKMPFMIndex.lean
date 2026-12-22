import Mathlib.Tactic

/-!
# Merkle Tree, van Emde Boas, Aho-Corasick, Knuth-Morris-Pratt, and FM-Index

Five hashing, string-algorithm, and succinct-structure theorems:
1. Binary Merkle tree node count: sum_{k < h} 2^k = 2^h - 1 (complete tree size).
2. van Emde Boas square-root cluster decomposition: (2^k) * (2^k) = 2^(2*k).
3. Aho-Corasick failure-link depth strictly decreases along every nonempty fallback step.
4. Knuth-Morris-Pratt shift invariant: mismatch at prefix length j skips safely by j - pi(j) >= 1.
5. FM-index LF-mapping count monotonicity: C[c] + rank_c(i) grows monotonically in row i.
-/

namespace J0MerkleVEBAhoCorasickKMPFMIndex

/-- Binary Merkle tree internal-plus-leaf node count satisfies sum_{k < h} 2^k + 1 = 2^h. -/
theorem merkle_complete_node_count (h : ℕ) :
    (∑ k ∈ Finset.range h, 2 ^ k) + 1 = 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- van Emde Boas universe split factorizes 2^(2*k) into 2^k clusters of size 2^k. -/
theorem veb_universe_split (k : ℕ) :
    2 ^ k * 2 ^ k = 2 ^ (2 * k) ∧ 1 ≤ 2 ^ k := by
  refine ⟨?_, Nat.one_le_pow k 2 (by omega)⟩
  rw [← pow_add, show k + k = 2 * k by omega]

/-- Aho-Corasick failure-link chain reaches root in at most depth steps (strict decrease). -/
theorem aho_corasick_fail_decrease (depth : ℕ → ℕ) (hdec : ∀ s, 0 < depth s → depth (s + 1) < depth s)
    (k : ℕ) (hpos : ∀ i < k, 0 < depth i) :
    depth k + k ≤ depth 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => hpos i (by omega))
    have h2 := hdec k (hpos k (by omega))
    omega

/-- KMP safe shift step: proper border pi < j guarantees positive advance 1 <= j - pi. -/
theorem kmp_shift_positive (j pi : ℕ) (hproper : pi < j) :
    1 ≤ j - pi ∧ pi + (j - pi) = j := by
  omega

/-- FM-index LF-mapping offset C + r1 <= C + r2 preserves rank monotonicity across prefixes. -/
theorem fm_index_lf_monotone (C r1 r2 : ℕ) (hle : r1 ≤ r2) :
    C + r1 ≤ C + r2 ∧ (r1 < r2 → C + r1 < C + r2) := by
  omega

end J0MerkleVEBAhoCorasickKMPFMIndex
