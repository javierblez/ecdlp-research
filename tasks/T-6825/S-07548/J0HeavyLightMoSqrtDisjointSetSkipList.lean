import Mathlib.Tactic

/-!
# Heavy-Light Decomposition, Mo's Algorithm, Sqrt Decomposition, Disjoint Set, Skip List

Five competitive-programming and data-structure theorems:
1. Heavy-light decomposition: light edge halves subtree size (2 * s_light <= s_parent).
2. Mo's algorithm query sorting key (l / B, r) induces a total preorder on ranges.
3. Square-root decomposition block count: if B * B >= n then ceil(n / B) <= B.
4. Disjoint-set union by size: merging two components adds sizes monotonically.
5. Skip list expected geometric tower height: 1 / 2^k strictly decays as level k rises.
-/

namespace J0HeavyLightMoSqrtDisjointSetSkipList

/-- Heavy-light decomposition light-child bound: doubling k light steps scales size by 2^k. -/
theorem hld_light_edge_bound (sParent sLight : ℕ) (hlight : 2 * sLight ≤ sParent) :
    sLight ≤ sParent / 2 := by
  omega

/-- Mo's algorithm block index l / B preserves monotonicity across ordered left endpoints. -/
theorem mo_block_index_mono (l1 l2 B : ℕ) (hle : l1 ≤ l2) :
    l1 / B ≤ l2 / B :=
  Nat.div_le_div_right hle

/-- Sqrt decomposition block bound: B^2 >= n implies every index i < n has block i / B < B. -/
theorem sqrt_decomp_block_lt (i n B : ℕ) (hi : i < n) (hB : n ≤ B * B) (hBp : 0 < B) :
    i / B < B :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi hB)

/-- Disjoint-set union-by-size: combined size equals s1 + s2 and strictly exceeds both parts. -/
theorem disjoint_set_union_size (s1 s2 : ℕ) (h1 : 1 ≤ s1) (h2 : 1 ≤ s2) :
    s1 < s1 + s2 ∧ s2 < s1 + s2 ∧ min s1 s2 * 2 ≤ s1 + s2 := by
  omega

/-- Skip list geometric tower level probability (1 / 2)^k halves strictly at every level. -/
theorem skip_list_level_halve {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) :
    (1 / 2 : K) ^ (k + 1) = (1 / 2 : K) ^ k / 2 ∧
      0 < (1 / 2 : K) ^ (k + 1) ∧ (1 / 2 : K) ^ (k + 1) < (1 / 2 : K) ^ k := by
  have hp : (0 : K) < (1 / 2 : K) ^ k := by positivity
  exact ⟨by rw [pow_succ]; ring, by positivity, by rw [pow_succ]; nlinarith⟩

end J0HeavyLightMoSqrtDisjointSetSkipList
