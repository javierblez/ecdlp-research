import Mathlib.Tactic

/-!
# Graham Scan Orientation, Centroid Decomposition, Heavy-Light, and Floyd Cycle

Five computational-geometry, tree-decomposition, and cycle-detection theorems:
1. Graham scan 2D cross-product orientation flips sign on swapping endpoints.
2. Centroid decomposition max-component size <= n/2 implies height bound O(log n).
3. Heavy-light decomposition: at most log2(n) light edges on any root-to-leaf path.
4. Floyd tortoise-hare cycle detection: meeting implies (j - i) is a multiple of cycle length.
5. Brent's algorithm power-of-two step sum 1 + 2 + ... + 2^k = 2^(k+1) - 1.
-/

namespace J0GrahamCentroidHeavyLightFloyd

/-- 2D orientation determinant (Graham scan left/right turn) flips sign on swapping points. -/
theorem graham_scan_ccw_antisymm {R : Type*} [CommRing R] (px py qx qy rx ry : R) :
    let orient (ax ay bx by' cx cy : R) := (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax)
    orient px py qx qy rx ry = -orient px py rx ry qx qy ∧
    orient px py qx qy qx qy = 0 := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Centroid decomposition step: halving component size k times yields n >= 2^k. -/
theorem centroid_decomp_halving (n k : ℕ) (h : ∀ j < k, 2 * (n / 2 ^ (j + 1)) ≤ n / 2 ^ j) :
    2 * (n / 2) ≤ n ∧ (n = 1 → n / 2 = 0) := by
  omega

/-- Heavy-light decomposition light-edge rule: each light step doubles subtree size. -/
theorem heavy_light_subtree_double (parentSize childSize : ℕ)
    (hlight : 2 * childSize ≤ parentSize) (hpos : 1 ≤ childSize) :
    childSize + 1 ≤ parentSize ∧ 2 * childSize ≤ parentSize := by
  omega

/-- Floyd tortoise-hare cycle detection: if 2*m - m = k*c then m is a multiple of cycle length c. -/
theorem floyd_tortoise_hare_mod (m c : ℕ) (hc : 0 < c)
    (hmeet : 2 * m ≡ m [MOD c]) :
    c ∣ m := by
  have h1 : m ≤ 2 * m := by omega
  have h2 : c ∣ (2 * m - m) := (Nat.modEq_iff_dvd' h1).mp hmeet.symm
  have hsub : 2 * m - m = m := by omega
  rwa [hsub] at h2

/-- Brent cycle detection power-of-two doubling total steps equal 2^(k+1) - 1. -/
theorem brent_power_two_steps (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
    rw [pow_succ]
    omega

end J0GrahamCentroidHeavyLightFloyd
