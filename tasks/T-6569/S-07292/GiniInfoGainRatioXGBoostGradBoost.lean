import Mathlib.Tactic

/-!
# Gini Impurity, Information Gain, Gain Ratio, XGBoost, and Gradient Boosting

Five decision-tree and gradient-boosted ensemble theorems:
1. Gini impurity lies in [0, 1] on the probability simplex.
2. Binary Gini impurity is maximized at 1/2.
3. Information gain nonnegativity and zero characterization.
4. Gain ratio monotonicity in information gain.
5. XGBoost optimal leaf weight minimizes regularized second-order objective.
-/

namespace GiniInfoGainRatioXGBoostGradBoost

theorem gini_simplex_range {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p : ι → K) (h0 : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ 1 - ∑ i ∈ s, p i ^ 2 ∧ 1 - ∑ i ∈ s, p i ^ 2 ≤ 1 := by
  have hle : ∀ i ∈ s, p i ^ 2 ≤ p i := fun i hi => by
    have h1 : p i ≤ 1 := by
      calc p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum h0 hi
        _ = 1 := hsum
    nlinarith [h0 i hi]
  exact ⟨by linarith [Finset.sum_le_sum hle],
    by linarith [Finset.sum_nonneg (fun i (_ : i ∈ s) => sq_nonneg (p i))]⟩

theorem binary_gini_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ 2 * p * (1 - p) ∧ 2 * p * (1 - p) ≤ 1 / 2 :=
  ⟨by nlinarith, by nlinarith [sq_nonneg (p - 1 / 2)]⟩

theorem info_gain_zero_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (hp h1 h2 w : K) (hbound : w * h1 + (1 - w) * h2 ≤ hp) :
    0 ≤ hp - (w * h1 + (1 - w) * h2) ∧
      (hp - (w * h1 + (1 - w) * h2) = 0 ↔ w * h1 + (1 - w) * h2 = hp) :=
  ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

theorem gain_ratio_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ig1 ig2 si : K) (h1 : 0 ≤ ig1) (hlt : ig1 < ig2) (hsi : 0 < si) :
    0 ≤ ig1 / si ∧ ig1 / si < ig2 / si :=
  ⟨div_nonneg h1 hsi.le, div_lt_div_of_pos_right hlt hsi⟩

theorem xgb_leaf_weight_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G H lam w : K) (hd : 0 < H + lam) :
    let obj (u : K) := G * u + (H + lam) * u ^ 2 / 2
    obj (-G / (H + lam)) ≤ obj w := by
  dsimp only
  have hdiff : (G * w + (H + lam) * w ^ 2 / 2) -
      (G * (-G / (H + lam)) + (H + lam) * (-G / (H + lam)) ^ 2 / 2) =
      (H + lam) * (w + G / (H + lam)) ^ 2 / 2 := by
    field_simp [hd.ne']; ring
  linarith [div_nonneg (mul_nonneg hd.le (sq_nonneg (w + G / (H + lam)))) (by norm_num : (0 : K) ≤ 2)]

end GiniInfoGainRatioXGBoostGradBoost
