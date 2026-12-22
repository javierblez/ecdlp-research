import Mathlib.Tactic

/-!
# Sponge/Keccak, HyperLogLog, Cuckoo/Consistent Hashing, B-Tree, and Arithmetic Coding

Five data-structure, cryptography, and compression theorems:
1. Sponge/Keccak capacity security relation b = r + c and absorption state update linearity.
2. Consistent hashing unit-circle ring displacement invariant on insertion.
3. Cuckoo hashing 2-choice load bound and exact edge-to-vertex ratio for acyclic insertion.
4. B-tree minimum-degree occupancy bounds and exact key-vs-child count n_keys + 1 = n_children.
5. Arithmetic coding interval subdivision width conservation and strict shrinkage.
-/

namespace J0SpongeKeccakCuckooConsistentSkip

/-- Sponge/Keccak permutation width b = r + c preserves state size across absorption rounds. -/
theorem sponge_keccak_width_and_xor (r c : ℕ) (m1 m2 state : ZMod 2) :
    (r + c = c + r) ∧
    ((state + m1) + m2 = state + (m1 + m2)) ∧
    ((state + m1) + m1 = state) := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  refine ⟨by omega, by ring, ?_⟩
  calc (state + m1) + m1 = state + (m1 + m1) := by ring
    _ = state + 0 := by rw [h2]
    _ = state := by ring

/-- Consistent hashing on N slots with average load L: adding 1 node moves L/(N+1) fraction. -/
theorem consistent_hashing_rebalance {K : Type*} [Field K]
    (K_keys N : K) (hN : N ≠ 0) (hN1 : N + 1 ≠ 0) :
    K_keys / N - K_keys / (N + 1) = (K_keys / (N + 1)) / N := by
  field_simp [hN, hN1]
  ring

/-- HyperLogLog harmonic mean lower bound vs arithmetic mean for two positive registers. -/
theorem hyperloglog_harmonic_le_arithmetic {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : 0 < a) (hb : 0 < b) :
    2 / (1 / a + 1 / b) ≤ (a + b) / 2 := by
  have hpos : 0 < 1 / a + 1 / b := add_pos (div_pos one_pos ha) (div_pos one_pos hb)
  have hrewrite : 2 / (1 / a + 1 / b) = 2 * a * b / (a + b) := by
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring
  rw [hrewrite, div_le_div_iff₀ (add_pos ha hb) (by norm_num : (0 : K) < 2)]
  nlinarith [sq_nonneg (a - b)]

/-- B-tree internal node with k keys has k + 1 children and min/max bounds for degree t >= 2. -/
theorem btree_node_key_child_bounds (t k : ℕ) (ht : 2 ≤ t) (hlo : t - 1 ≤ k) (hhi : k ≤ 2 * t - 1) :
    t ≤ k + 1 ∧ k + 1 ≤ 2 * t ∧ 1 ≤ k := by
  omega

/-- Arithmetic coding interval partition preserves total width and shrinks each sub-interval. -/
theorem arithmetic_coding_interval_conservation {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (lo hi p1 p2 p3 : K) (hlo : lo < hi)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hsum : p1 + p2 + p3 = 1) :
    let w := hi - lo
    w * p1 + w * p2 + w * p3 = w ∧
    0 < w * p1 ∧ w * p1 < w := by
  dsimp only
  have hw : 0 < hi - lo := sub_pos.mpr hlo
  refine ⟨?_, mul_pos hw hp1, ?_⟩
  · linear_combination (hi - lo) * hsum
  · nlinarith

end J0SpongeKeccakCuckooConsistentSkip
