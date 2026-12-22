import Mathlib.Tactic

/-!
# Merkle Tree, van Emde Boas, Aho-Corasick, Knuth-Morris-Pratt, and FM-Index

Five hashing, string-algorithm, and succinct-structure theorems:
1. Binary Merkle tree node count.
2. van Emde Boas universe split.
3. Aho-Corasick failure-link depth decrease.
4. KMP positive safe shift.
5. FM-index LF-mapping monotonicity.
-/

namespace MerkleVEBAhoCorasickKMPFMIndex

theorem merkle_nodes (h : ℕ) :
    (∑ k ∈ Finset.range h, 2 ^ k) + 1 = 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem veb_split (k : ℕ) :
    2 ^ k * 2 ^ k = 2 ^ (2 * k) ∧ 1 ≤ 2 ^ k :=
  ⟨by rw [← pow_add, show k + k = 2 * k by omega], Nat.one_le_pow k 2 (by omega)⟩

theorem aho_fail_dec (depth : ℕ → ℕ) (hdec : ∀ s, 0 < depth s → depth (s + 1) < depth s)
    (k : ℕ) (hpos : ∀ i < k, 0 < depth i) :
    depth k + k ≤ depth 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => hpos i (by omega))
    have h2 := hdec k (hpos k (by omega))
    omega

theorem kmp_shift_pos (j pi : ℕ) (hproper : pi < j) :
    1 ≤ j - pi ∧ pi + (j - pi) = j := by
  omega

theorem fm_lf_mono (C r1 r2 : ℕ) (hle : r1 ≤ r2) :
    C + r1 ≤ C + r2 ∧ (r1 < r2 → C + r1 < C + r2) := by
  omega

end MerkleVEBAhoCorasickKMPFMIndex
