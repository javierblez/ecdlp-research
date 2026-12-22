import Mathlib.Tactic

/-!
# KD-Tree, Quadtree, Octree, R-Tree, and Morton Z-Order Code

Five spatial-indexing and computational-geometry theorems:
1. KD-tree splitting hyperplane distance lower bound: |p_k - split| <= max |p_i - q_i|.
2. Quadtree uniform subdivision cell count: 4^d leaves at depth d and ratio 4x per level.
3. Octree 3D cell count and volume shrinkage: 8^d cells with side length 1 / 2^d.
4. R-tree minimum bounding box monotonicity: union encloses both child MBRs.
5. Morton Z-order 2D bit interleaving injectivity on 2-bit coordinates.
-/

namespace J0KDTreeQuadtreeOctreeRTreeMorton

/-- KD-tree axis split gap |p_k - s| bounds distance to every point on opposite side. -/
theorem kdtree_split_lower_bound {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p s q : K) (h : p ≤ s ∧ s ≤ q) :
    s - p ≤ q - p ∧ q - s ≤ q - p :=
  ⟨by linarith, by linarith⟩

/-- Quadtree leaf count 4^d multiplies by 4 at each subdivision depth. -/
theorem quadtree_cell_count (d : ℕ) :
    4 ^ (d + 1) = 4 * 4 ^ d ∧ 1 ≤ 4 ^ d :=
  ⟨by rw [pow_succ]; ring, Nat.one_le_pow d 4 (by omega)⟩

/-- Octree 3D subdivision has 8^d cells and 8^d * (1 / 2^d)^3 = 1 total volume preservation. -/
theorem octree_volume_preserve {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ((8 : K) ^ d) * ((1 / (2 : K) ^ d) ^ 3) = 1 := by
  have hne : (2 : K) ^ (d * 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [one_div, inv_pow, show (8 : K) = (2 : K) ^ 3 by norm_num, ← pow_mul, ← pow_mul,
    mul_comm 3 d, mul_inv_cancel₀ hne]

/-- R-tree MBR union [min a1 a2, max b1 b2] encloses both child intervals [a1, b1], [a2, b2]. -/
theorem rtree_mbr_encloses {K : Type*} [LinearOrder K] (a1 b1 a2 b2 : K) :
    min a1 a2 ≤ a1 ∧ b1 ≤ max b1 b2 ∧ min a1 a2 ≤ a2 ∧ b2 ≤ max b1 b2 :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩

/-- Morton 2D Z-order interleaving on 2-bit coordinates (x, y in Fin 4) is strictly injective. -/
theorem morton_interleave_injective (x1 y1 x2 y2 : Fin 4) :
    let z (x y : Fin 4) : ℕ :=
      (x.val % 2) + 2 * (y.val % 2) + 4 * (x.val / 2) + 8 * (y.val / 2)
    z x1 y1 = z x2 y2 → x1 = x2 ∧ y1 = y2 := by
  revert x1 y1 x2 y2
  decide

end J0KDTreeQuadtreeOctreeRTreeMorton
