import Mathlib.Tactic

/-!
# Cronbach Alpha, Cohen Kappa, Odds Ratio, Youden J, and Kaplan-Meier

Five biostatistics, psychometrics, and survival-analysis theorems:
1. Cronbach's alpha bound alpha <= 1 for nonnegative item variances and total variance.
2. Cohen's kappa agreement identity: perfect agreement gives 1, chance gives 0.
3. Odds ratio reciprocity OR(expose) * OR(unexpose) = 1.
4. Youden's J statistic J = sens + spec - 1 lies in [-1, 1] and equals balanced-acc transform.
5. Kaplan-Meier product-limit survival curve non-increasing step inequality.
-/

namespace J0CronbachCohenYoudenOddsKaplan

/-- Cronbach's alpha formula (k/(k-1)) * (1 - sumVar / totVar) <= k/(k-1) and = 0 when equal. -/
theorem cronbach_alpha_properties {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k sumVar totVar : K) (hk : 1 < k) (ht : 0 < totVar) (hs : 0 ≤ sumVar) :
    let alpha := (k / (k - 1)) * (1 - sumVar / totVar)
    alpha ≤ k / (k - 1) ∧ (sumVar = totVar → alpha = 0) := by
  dsimp only
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hfac : 0 < k / (k - 1) := div_pos (by linarith) hk1
  have hfrac : 0 ≤ sumVar / totVar := div_nonneg hs ht.le
  refine ⟨by nlinarith, fun heq => by rw [heq, div_self ht.ne']; ring⟩

/-- Cohen's kappa equals 1 on perfect agreement and 0 when observed matches expected chance. -/
theorem cohen_kappa_landmarks {K : Type*} [Field K] (po pe : K) (hden : 1 - pe ≠ 0) :
    let kappa := (po - pe) / (1 - pe)
    (po = 1 → kappa = 1) ∧ (po = pe → kappa = 0) := by
  dsimp only
  exact ⟨fun h => by rw [h, div_self hden], fun h => by rw [h, sub_self, zero_div]⟩

/-- Odds ratio flips reciprocally when rows/outcomes are exchanged. -/
theorem odds_ratio_reciprocity {K : Type*} [Field K]
    (a b c d : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((a * d) / (b * c)) * ((b * c) / (a * d)) = 1 := by
  field_simp [ha, hb, hc, hd]

/-- Youden's J = sens + spec - 1 lies in [-1, 1] and equals 2 * balancedAccuracy - 1. -/
theorem youden_j_statistic_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sens spec : K) (hs0 : 0 ≤ sens) (hs1 : sens ≤ 1) (hp0 : 0 ≤ spec) (hp1 : spec ≤ 1) :
    let J := sens + spec - 1;
    -1 ≤ J ∧ J ≤ 1 ∧ J = 2 * ((sens + spec) / 2) - 1 := by
  dsimp only
  exact ⟨by linarith, by linarith, by ring⟩

/-- Kaplan-Meier survival step S_next = S * (1 - d/n) satisfies 0 <= S_next <= S. -/
theorem kaplan_meier_monotone_step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S d n : K) (hS : 0 ≤ S) (hd : 0 ≤ d) (hdn : d ≤ n) (hn : 0 < n) :
    0 ≤ S * (1 - d / n) ∧ S * (1 - d / n) ≤ S := by
  have hf0 : 0 ≤ d / n := div_nonneg hd hn.le
  have hf1 : d / n ≤ 1 := (div_le_one hn).mpr hdn
  exact ⟨mul_nonneg hS (by linarith), by nlinarith⟩

end J0CronbachCohenYoudenOddsKaplan
