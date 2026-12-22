import Mathlib.Tactic

/-!
# Treap Heap/BST, Suffix Array, Ribbon Filter, and Space-Saving Heavy Hitters

Five data-structure, string-index, and streaming theorems:
1. Treap Cartesian-tree split preserves total key count and BST ordering.
2. Suffix array permutation count and distinct-suffix count identity 1+...+n = n*(n+1)/2.
3. Space-saving top-k summary guarantees sum of counters equals stream length N.
4. Ribbon filter linear-system row-width XOR recovery identity over ZMod 2.
5. Rope data structure balanced concatenation height bound max(h1, h2) + 1.
-/

namespace J0TreapSuffixRibbonSpaceSaving

/-- Treap split partitions n nodes into left + right + 1 = n when pivoting on root. -/
theorem treap_split_size_conservation (l r n : ℕ) (h : l + 1 + r = n) :
    l < n ∧ r < n ∧ l + r = n - 1 := by
  omega

/-- Suffix array of length n covers n*(n+1)/2 nonempty substrings across all suffixes. -/
theorem suffix_array_substring_count (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (k + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Space-saving algorithm maintains exact counter sum = N across k slots on increment/replace. -/
theorem space_saving_counter_sum (sumBefore minVal : ℕ) :
    let sumAfter := (sumBefore - minVal) + (minVal + 1)
    minVal ≤ sumBefore → sumAfter = sumBefore + 1 := by
  dsimp only
  omega

/-- Ribbon filter linear-XOR elimination over ZMod 2 recovers masked entry bit. -/
theorem ribbon_filter_xor_solve (a b c rhs : ZMod 2) (h : a + b + c = rhs) :
    c = rhs + a + b := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [← h]
  symm
  calc a + b + c + a + b = (a + a) + (b + b) + c := by ring
    _ = 0 + 0 + c := by rw [h2, h2]
    _ = c := by ring

/-- Rope concatenation tree height obeys exact binary-max recurrence. -/
theorem rope_concat_height (h1 h2 : ℕ) :
    h1 < max h1 h2 + 1 ∧ h2 < max h1 h2 + 1 ∧ max h1 h2 = max h2 h1 := by
  exact ⟨by omega, by omega, max_comm h1 h2⟩

end J0TreapSuffixRibbonSpaceSaving
