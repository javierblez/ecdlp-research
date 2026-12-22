import Mathlib.Tactic

/-!
# Chebyshev Distance, Minkowski L_p Bound, Sorensen Complement, Gower, and Rank-1 Update

Five metric-geometry and similarity-kernel theorems:
1. 2D Chebyshev L_inf symmetry and triangle inequality.
2. Equivalence of L_inf and L_1 distances.
3. Sorensen-Dice dissimilarity identity and [0, 1] bounds.
4. Weighted Gower similarity [0, 1] bounds.
5. Scalar Sherman-Morrison inverse cancellation.
-/

namespace ChebyshevDistMinkowskiGowerRankOne

theorem chebyshev_triangle {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 y1 x2 y2 x3 y3 : K) :
    let d (a b c e : K) := max |a - c| |b - e|
    d x1 y1 x2 y2 = d x2 y2 x1 y1 ∧
      d x1 y1 x3 y3 ≤ d x1 y1 x2 y2 + d x2 y2 x3 y3 := by
  dsimp only
  refine ⟨by rw [abs_sub_comm x1 x2, abs_sub_comm y1 y2], max_le ?_ ?_⟩
  · calc |x1 - x3| ≤ |x1 - x2| + |x2 - x3| := abs_sub_le x1 x2 x3
      _ ≤ max |x1 - x2| |y1 - y2| + max |x2 - x3| |y2 - y3| :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |y1 - y3| ≤ |y1 - y2| + |y2 - y3| := abs_sub_le y1 y2 y3
      _ ≤ max |x1 - x2| |y1 - y2| + max |x2 - x3| |y2 - y3| :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

theorem minkowski_equiv {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (dx dy : K) :
    max |dx| |dy| ≤ |dx| + |dy| ∧ |dx| + |dy| ≤ 2 * max |dx| |dy| :=
  ⟨max_le (by linarith [abs_nonneg dy]) (by linarith [abs_nonneg dx]),
    by linarith [le_max_left |dx| |dy|, le_max_right |dx| |dy|]⟩

theorem sorensen_dissim_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hden : 0 < a + b) :
    1 - (2 * c) / (a + b) = (a + b - 2 * c) / (a + b) ∧
      0 ≤ (a + b - 2 * c) / (a + b) ∧ (a + b - 2 * c) / (a + b) ≤ 1 :=
  ⟨by field_simp [hden.ne'], div_nonneg (by linarith) hden.le,
    (div_le_one hden).mpr (by linarith)⟩

theorem gower_sim_range {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w sim : ι → K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs0 : ∀ i ∈ s, 0 ≤ sim i) (hs1 : ∀ i ∈ s, sim i ≤ 1)
    (hden : 0 < ∑ i ∈ s, w i) :
    0 ≤ (∑ i ∈ s, w i * sim i) / (∑ i ∈ s, w i) ∧
      (∑ i ∈ s, w i * sim i) / (∑ i ∈ s, w i) ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hs0 i hi))) hden.le,
    (div_le_one hden).mpr ?_⟩
  calc ∑ i ∈ s, w i * sim i
      ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hs1 i hi) (hw i hi))
    _ = ∑ i ∈ s, w i := by simp

theorem sherman_morrison_id {K : Type*} [Field K] (u v : K) (hne : 1 + u * v ≠ 0) :
    (1 + u * v) * (1 - (u * v) / (1 + u * v)) = 1 := by
  field_simp [hne]; ring

end ChebyshevDistMinkowskiGowerRankOne
