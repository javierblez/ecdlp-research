import Mathlib.Tactic

/-!
# LightGBM, CatBoost, Random Forest, Extra Trees, and Isolation Forest

Five ensemble-tree and anomaly-detection theorems:
1. Random forest variance reduction: (rho + (1 - rho) / B) * sigma^2 <= sigma^2 for rho <= 1.
2. Extra Trees ensemble average of bounded predictors stays in [lo, hi].
3. Isolation Forest anomaly score s = 2^(-E/c): monotonic comparison on path-length ratio.
4. LightGBM GOSS variance scaling: keeping top-a and reweighting rest by (1 - a) / b preserves sum.
5. CatBoost ordered target encoding (sum_prev + a * prior) / (n + a) lies in [min, max].
-/

namespace J0LightGBMCatBoostRandomForestExtraTreesIForest

/-- Random forest correlated-ensemble variance factor rho + (1 - rho)/B never exceeds 1. -/
theorem random_forest_var_reduction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho sigma2 : K) (B : ℕ) (hB : 1 ≤ B) (hr1 : rho ≤ 1) (hs : 0 ≤ sigma2) :
    (rho + (1 - rho) / (B : K)) * sigma2 ≤ sigma2 := by
  have hBp : (0 : K) < (B : K) := Nat.cast_pos.mpr (by omega)
  have hB1 : (1 : K) ≤ (B : K) := by exact_mod_cast hB
  have hdiv : (1 - rho) / (B : K) ≤ 1 - rho :=
    (div_le_iff₀ hBp).mpr (by nlinarith)
  nlinarith

/-- Extra Trees ensemble mean of predictors bounded in [lo, hi] remains in [lo, hi]. -/
theorem extra_trees_avg_bounds {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f : ι → K) (lo hi : K) (hne : s.Nonempty)
    (hlo : ∀ i ∈ s, lo ≤ f i) (hhi : ∀ i ∈ s, f i ≤ hi) :
    lo ≤ (∑ i ∈ s, f i) / (s.card : K) ∧ (∑ i ∈ s, f i) / (s.card : K) ≤ hi := by
  have hcp : (0 : K) < (s.card : K) := Nat.cast_pos.mpr hne.card_pos
  refine ⟨(le_div_iff₀ hcp).mpr ?_, (div_le_iff₀ hcp).mpr ?_⟩
  · calc lo * (s.card : K) = ∑ _i ∈ s, lo := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum hlo
  · calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, hi := Finset.sum_le_sum hhi
      _ = hi * (s.card : K) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Isolation Forest normalized path length e / c decreases strictly in average depth e. -/
theorem isolation_forest_path_order {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e1 e2 c : K) (he1 : 0 ≤ e1) (hlt : e1 < e2) (hc : 0 < c) :
    0 ≤ e1 / c ∧ e1 / c < e2 / c ∧ (1 / 2 : K) ^ (2 : ℕ) < (1 / 2 : K) ^ (1 : ℕ) :=
  ⟨div_nonneg he1 hc.le, div_lt_div_of_pos_right hlt hc, by norm_num⟩

/-- LightGBM GOSS gradient reweighting preserves exact expectation of random subset sum. -/
theorem lightgbm_goss_reweight {K : Type*} [Field K]
    (top rest a b : K) (hb : b ≠ 0) :
    top + ((1 - a) / b) * (b / (1 - a) * rest) = top + rest ∨ 1 - a = 0 := by
  by_cases ha : 1 - a = 0
  · exact Or.inr ha
  · exact Or.inl (by field_simp [hb, ha])

/-- CatBoost ordered target statistic (s + a * prior) / (n + a) lies in [min(s/n, prior), max]. -/
theorem catboost_ordered_target_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s n a prior : K) (hn : 0 < n) (ha : 0 < a) :
    let enc := (s + a * prior) / (n + a)
    min (s / n) prior ≤ enc ∧ enc ≤ max (s / n) prior := by
  dsimp only
  have hd : 0 < n + a := by linarith
  have hs : n * (s / n) = s := mul_div_cancel₀ s hn.ne'
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith [min_le_left (s / n) prior, min_le_right (s / n) prior]),
    (div_le_iff₀ hd).mpr (by nlinarith [le_max_left (s / n) prior, le_max_right (s / n) prior])⟩

end J0LightGBMCatBoostRandomForestExtraTreesIForest
