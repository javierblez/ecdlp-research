import Mathlib.Tactic

/-!
# Heavy-Light Decomposition, Mo's Algorithm, Sqrt Decomposition, Disjoint Set, Skip List

Five competitive-programming and data-structure theorems:
1. HLD light-child size bound.
2. Mo's algorithm block-index monotonicity.
3. Sqrt-decomposition block index bound.
4. Disjoint-set union-by-size growth.
5. Skip-list geometric tower level halving.
-/

namespace HeavyLightMoSqrtDisjointSetSkipList

theorem hld_light_bound (sParent sLight : ℕ) (hlight : 2 * sLight ≤ sParent) :
    sLight ≤ sParent / 2 := by
  omega

theorem mo_block_mono (l1 l2 B : ℕ) (hle : l1 ≤ l2) : l1 / B ≤ l2 / B :=
  Nat.div_le_div_right hle

theorem sqrt_block_lt (i n B : ℕ) (hi : i < n) (hB : n ≤ B * B) (hBp : 0 < B) :
    i / B < B :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi hB)

theorem dsu_union_size (s1 s2 : ℕ) (h1 : 1 ≤ s1) (h2 : 1 ≤ s2) :
    s1 < s1 + s2 ∧ s2 < s1 + s2 ∧ min s1 s2 * 2 ≤ s1 + s2 := by
  omega

theorem skiplist_halve {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (k : ℕ) :
    (1 / 2 : K) ^ (k + 1) = (1 / 2 : K) ^ k / 2 ∧
      0 < (1 / 2 : K) ^ (k + 1) ∧ (1 / 2 : K) ^ (k + 1) < (1 / 2 : K) ^ k := by
  have hp : (0 : K) < (1 / 2 : K) ^ k := by positivity
  exact ⟨by rw [pow_succ]; ring, by positivity, by rw [pow_succ]; nlinarith⟩

end HeavyLightMoSqrtDisjointSetSkipList
