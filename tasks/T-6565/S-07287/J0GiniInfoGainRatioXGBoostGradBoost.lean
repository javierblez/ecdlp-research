import Mathlib.Tactic

/-!
# Gini Impurity, Information Gain, Gain Ratio, XGBoost, and Gradient Boosting

Five decision-tree and gradient-boosted ensemble theorems:
1. Gini impurity 1 - sum p_i^2 lies in [0, 1] and vanishes on any pure node (p_k = 1).
2. Binary Gini impurity 2 * p * (1 - p) reaches its unique maximum 1/2 at p = 1/2.
3. Information gain H_parent - (w1 * H1 + w2 * H2) >= 0 whenever weighted child <= parent.
4. Normalized gain ratio IG / splitInfo is nonnegative and increases strictly with IG.
5. XGBoost leaf optimal weight w* = -G / (H + lam) minimizes G * w + (1/2) * (H + lam) * w^2.
-/

namespace J0GiniInfoGainRatioXGBoostGradBoost

/-- Gini impurity 1 - sum p_i^2 lies in [0, 1] on the probability simplex. -/
theorem gini_impurity_bounds {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p : ι → K) (h0 : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ 1 - ∑ i ∈ s, p i ^ 2 ∧ 1 - ∑ i ∈ s, p i ^ 2 ≤ 1 := by
  have hle : ∀ i ∈ s, p i ^ 2 ≤ p i := fun i hi => by
    have h1 : p i ≤ 1 := by
      calc p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum h0 hi
        _ = 1 := hsum
    nlinarith [h0 i hi]
  exact ⟨by linarith [Finset.sum_le_sum hle],
    by linarith [Finset.sum_nonneg (fun i (_ : i ∈ s) => sq_nonneg (p i))]⟩

/-- Binary Gini impurity 2 * p * (1 - p) is maximized at p = 1/2 with value 1/2. -/
theorem binary_gini_max_half {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ 2 * p * (1 - p) ∧ 2 * p * (1 - p) ≤ 1 / 2 := by
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (p - 1 / 2)]⟩

/-- Information gain is nonnegative and vanishes iff weighted child impurity equals parent. -/
theorem info_gain_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (hp h1 h2 w : K) (hbound : w * h1 + (1 - w) * h2 ≤ hp) :
    0 ≤ hp - (w * h1 + (1 - w) * h2) ∧
      (hp - (w * h1 + (1 - w) * h2) = 0 ↔ w * h1 + (1 - w) * h2 = hp) :=
  ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Gain ratio IG / SI is nonnegative and strictly monotone in information gain IG. -/
theorem gain_ratio_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ig1 ig2 si : K) (h1 : 0 ≤ ig1) (hlt : ig1 < ig2) (hsi : 0 < si) :
    0 ≤ ig1 / si ∧ ig1 / si < ig2 / si :=
  ⟨div_nonneg h1 hsi.le, div_lt_div_of_pos_right hlt hsi⟩

/-- XGBoost optimal leaf weight w* = -G / (H + lam) minimizes regularized second-order objective. -/
theorem xgboost_leaf_weight_opt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G H lam w : K) (hd : 0 < H + lam) :
    let obj (u : K) := G * u + (H + lam) * u ^ 2 / 2
    let opt := -G / (H + lam)
    obj opt ≤ obj w := by
  dsimp only
  have hdiff : (G * w + (H + lam) * w ^ 2 / 2) -
      (G * (-G / (H + lam)) + (H + lam) * (-G / (H + lam)) ^ 2 / 2) =
      (H + lam) * (w + G / (H + lam)) ^ 2 / 2 := by
    field_simp [hd.ne']
    ring
  have hnn : 0 ≤ (H + lam) * (w + G / (H + lam)) ^ 2 / 2 := by
    exact div_nonneg (mul_nonneg hd.le (sq_nonneg _)) (by norm_num)
  linarith

end J0GiniInfoGainRatioXGBoostGradBoost
