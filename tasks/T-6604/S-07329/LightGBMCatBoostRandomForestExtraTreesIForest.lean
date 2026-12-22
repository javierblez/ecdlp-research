import Mathlib.Tactic

/-!
# LightGBM, CatBoost, Random Forest, Extra Trees, and Isolation Forest

Five ensemble-tree and anomaly-detection theorems:
1. Random forest variance reduction factor <= 1.
2. Extra Trees ensemble mean remains in [lo, hi].
3. Isolation Forest normalized path length monotonicity.
4. LightGBM GOSS gradient reweighting identity.
5. CatBoost ordered target encoding stays in [min, max].
-/

namespace LightGBMCatBoostRandomForestExtraTreesIForest

theorem rf_var_reduction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho sigma2 : K) (B : ℕ) (hB : 1 ≤ B) (hr1 : rho ≤ 1) (hs : 0 ≤ sigma2) :
    (rho + (1 - rho) / (B : K)) * sigma2 ≤ sigma2 := by
  have hBp : (0 : K) < (B : K) := Nat.cast_pos.mpr (by omega)
  have hB1 : (1 : K) ≤ (B : K) := by exact_mod_cast hB
  nlinarith [(div_le_iff₀ hBp).mpr (by nlinarith : 1 - rho ≤ (1 - rho) * (B : K))]

theorem extra_trees_bounds {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f : ι → K) (lo hi : K) (hne : s.Nonempty)
    (hlo : ∀ i ∈ s, lo ≤ f i) (hhi : ∀ i ∈ s, f i ≤ hi) :
    lo ≤ (∑ i ∈ s, f i) / (s.card : K) ∧ (∑ i ∈ s, f i) / (s.card : K) ≤ hi := by
  have hcp : (0 : K) < (s.card : K) := Nat.cast_pos.mpr hne.card_pos
  refine ⟨(le_div_iff₀ hcp).mpr ?_, (div_le_iff₀ hcp).mpr ?_⟩
  · calc lo * (s.card : K) = ∑ _i ∈ s, lo := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum hlo
  · calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, hi := Finset.sum_le_sum hhi
      _ = hi * (s.card : K) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem iforest_path_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e1 e2 c : K) (he1 : 0 ≤ e1) (hlt : e1 < e2) (hc : 0 < c) :
    0 ≤ e1 / c ∧ e1 / c < e2 / c ∧ (1 / 2 : K) ^ (2 : ℕ) < (1 / 2 : K) ^ (1 : ℕ) :=
  ⟨div_nonneg he1 hc.le, div_lt_div_of_pos_right hlt hc, by norm_num⟩

theorem goss_reweight_id {K : Type*} [Field K]
    (top rest a b : K) (hb : b ≠ 0) :
    top + ((1 - a) / b) * (b / (1 - a) * rest) = top + rest ∨ 1 - a = 0 := by
  by_cases ha : 1 - a = 0
  · exact Or.inr ha
  · exact Or.inl (by field_simp [hb, ha])

theorem catboost_target_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s n a prior : K) (hn : 0 < n) (ha : 0 < a) :
    let enc := (s + a * prior) / (n + a)
    min (s / n) prior ≤ enc ∧ enc ≤ max (s / n) prior := by
  dsimp only
  have hd : 0 < n + a := by linarith
  have hs : n * (s / n) = s := mul_div_cancel₀ s hn.ne'
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith [min_le_left (s / n) prior, min_le_right (s / n) prior]),
    (div_le_iff₀ hd).mpr (by nlinarith [le_max_left (s / n) prior, le_max_right (s / n) prior])⟩

end LightGBMCatBoostRandomForestExtraTreesIForest
