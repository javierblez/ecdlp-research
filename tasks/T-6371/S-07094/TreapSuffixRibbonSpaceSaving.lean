import Mathlib.Tactic

/-!
# Treap, Suffix Array, Ribbon Filter, Space-Saving, and Rope Data Structure

Five data-structure, string-index, and streaming theorems:
1. Treap split size conservation.
2. Suffix array nonempty substring count n*(n+1)/2.
3. Space-saving counter sum conservation.
4. Ribbon filter linear XOR elimination over ZMod 2.
5. Rope concatenation binary-max height bound.
-/

namespace TreapSuffixRibbonSpaceSaving

theorem treap_split_size (l r n : ℕ) (h : l + 1 + r = n) :
    l < n ∧ r < n ∧ l + r = n - 1 := by omega

theorem suffix_substring_count (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (k + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem space_saving_sum (sumBefore minVal : ℕ) (h : minVal ≤ sumBefore) :
    (sumBefore - minVal) + (minVal + 1) = sumBefore + 1 := by omega

theorem ribbon_xor_solve (a b c rhs : ZMod 2) (h : a + b + c = rhs) :
    c = rhs + a + b := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [← h]
  symm
  calc a + b + c + a + b = (a + a) + (b + b) + c := by ring
    _ = 0 + 0 + c := by rw [h2, h2]
    _ = c := by ring

theorem rope_height_bound (h1 h2 : ℕ) :
    h1 < max h1 h2 + 1 ∧ h2 < max h1 h2 + 1 ∧ max h1 h2 = max h2 h1 :=
  ⟨by omega, by omega, max_comm h1 h2⟩

end TreapSuffixRibbonSpaceSaving
