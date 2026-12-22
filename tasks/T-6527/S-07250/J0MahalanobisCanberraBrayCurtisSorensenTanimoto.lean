import Mathlib.Tactic

/-!
# Mahalanobis Distance, Canberra, Bray-Curtis, Sorensen-Dice, and Tanimoto

Five multivariate-statistics and dissimilarity-metric theorems:
1. Diagonal Mahalanobis squared distance sum (x - y)^2 / v is symmetric and zero iff x = y.
2. Canberra single-term dissimilarity |x - y| / (|x| + |y|) lies in [0, 1] and is symmetric.
3. Bray-Curtis term |x - y| / (x + y) for x, y >= 0 lies in [0, 1] and equals 0 iff x = y.
4. Sorensen-Dice similarity 2 * c / (a + b) for 0 <= c <= min a b lies in [0, 1].
5. Tanimoto similarity c / (a + b - c) for 0 <= c <= min a b lies in [0, 1] and <= Sorensen.
-/

namespace J0MahalanobisCanberraBrayCurtisSorensenTanimoto

/-- Diagonal Mahalanobis squared distance is symmetric, nonnegative, and zero iff x = y. -/
theorem mahalanobis_diag_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (x y var : ι → K) (hv : ∀ i ∈ s, 0 < var i) :
    ∑ i ∈ s, (x i - y i) ^ 2 / var i = ∑ i ∈ s, (y i - x i) ^ 2 / var i ∧
      0 ≤ ∑ i ∈ s, (x i - y i) ^ 2 / var i ∧
      (∑ i ∈ s, (x i - y i) ^ 2 / var i = 0 ↔ ∀ i ∈ s, x i = y i) := by
  have hnn : ∀ i ∈ s, 0 ≤ (x i - y i) ^ 2 / var i := fun i hi =>
    div_nonneg (sq_nonneg _) (hv i hi).le
  refine ⟨by apply Finset.sum_congr rfl; intro i _; congr 1; ring,
    Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (h i hi)).resolve_right (hv i hi).ne')),
    fun h i hi => by simp [h i hi]⟩

/-- Canberra dissimilarity term |x - y| / (|x| + |y|) is symmetric and lies in [0, 1]. -/
theorem canberra_term_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hden : 0 < |x| + |y|) :
    |x - y| / (|x| + |y|) = |y - x| / (|y| + |x|) ∧
      0 ≤ |x - y| / (|x| + |y|) ∧ |x - y| / (|x| + |y|) ≤ 1 := by
  refine ⟨by rw [abs_sub_comm x y, add_comm |x| |y|], div_nonneg (abs_nonneg _) hden.le, ?_⟩
  exact (div_le_one hden).mpr (abs_sub x y)

/-- Bray-Curtis dissimilarity |x - y| / (x + y) for x, y >= 0 lies in [0, 1] and zero iff x = y. -/
theorem bray_curtis_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hden : 0 < x + y) :
    0 ≤ |x - y| / (x + y) ∧ |x - y| / (x + y) ≤ 1 ∧
      (|x - y| / (x + y) = 0 ↔ x = y) := by
  refine ⟨div_nonneg (abs_nonneg _) hden.le,
    (div_le_one hden).mpr (abs_le.mpr ⟨by linarith, by linarith⟩), ?_⟩
  rw [div_eq_zero_iff, or_iff_left hden.ne', abs_eq_zero, sub_eq_zero]

/-- Sorensen-Dice similarity 2*c / (a + b) lies in [0, 1] when 0 <= c <= a and c <= b. -/
theorem sorensen_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hden : 0 < a + b) :
    0 ≤ (2 * c) / (a + b) ∧ (2 * c) / (a + b) ≤ 1 :=
  ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Tanimoto similarity c / (a + b - c) lies in [0, 1] and never exceeds Sorensen-Dice. -/
theorem tanimoto_le_sorensen {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hden : 0 < a + b - c) :
    0 ≤ c / (a + b - c) ∧ c / (a + b - c) ≤ 1 ∧
      c / (a + b - c) ≤ (2 * c) / (a + b) := by
  have hab : 0 < a + b := by linarith
  refine ⟨div_nonneg hc hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_le_div_iff₀ hden hab]
  nlinarith

end J0MahalanobisCanberraBrayCurtisSorensenTanimoto
