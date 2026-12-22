import Mathlib.Tactic

/-!
# KD-Tree, Quadtree, Octree, R-Tree, and Morton Z-Order Code

Five spatial-indexing and computational-geometry theorems:
1. KD-tree splitting hyperplane distance lower bound.
2. Quadtree subdivision cell count recurrence.
3. Octree 3D total volume preservation.
4. R-tree minimum bounding box enclosure.
5. Morton 2D Z-order interleaving injectivity on Fin 4.
-/

namespace KDTreeQuadtreeOctreeRTreeMorton

theorem kdtree_split_bound {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p s q : K) (h : p ≤ s ∧ s ≤ q) :
    s - p ≤ q - p ∧ q - s ≤ q - p :=
  ⟨by linarith, by linarith⟩

theorem quadtree_count (d : ℕ) :
    4 ^ (d + 1) = 4 * 4 ^ d ∧ 1 ≤ 4 ^ d :=
  ⟨by rw [pow_succ]; ring, Nat.one_le_pow d 4 (by omega)⟩

theorem octree_volume {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ((8 : K) ^ d) * ((1 / (2 : K) ^ d) ^ 3) = 1 := by
  have hne : (2 : K) ^ (d * 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [one_div, inv_pow, show (8 : K) = (2 : K) ^ 3 by norm_num, ← pow_mul, ← pow_mul,
    mul_comm 3 d, mul_inv_cancel₀ hne]

theorem rtree_encloses {K : Type*} [LinearOrder K] (a1 b1 a2 b2 : K) :
    min a1 a2 ≤ a1 ∧ b1 ≤ max b1 b2 ∧ min a1 a2 ≤ a2 ∧ b2 ≤ max b1 b2 :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩

theorem morton_injective (x1 y1 x2 y2 : Fin 4) :
    let z (x y : Fin 4) : ℕ :=
      (x.val % 2) + 2 * (y.val % 2) + 4 * (x.val / 2) + 8 * (y.val / 2)
    z x1 y1 = z x2 y2 → x1 = x2 ∧ y1 = y2 := by
  revert x1 y1 x2 y2; decide

end KDTreeQuadtreeOctreeRTreeMorton
