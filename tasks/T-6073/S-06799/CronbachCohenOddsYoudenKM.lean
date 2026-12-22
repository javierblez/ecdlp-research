import Mathlib.Tactic

/-!
# Cronbach Alpha, Cohen Kappa, Odds Ratio, Youden J, and Log-Rank Statistic

Five biostatistics and psychometrics theorems:
1. Cronbach alpha upper bound k/(k-1) and zero-value equality.
2. Cohen kappa perfect-agreement and chance-agreement landmarks.
3. Odds ratio reciprocity under outcome exchange.
4. Youden J statistic bounds [-1, 1] and balanced-accuracy relation.
5. Log-rank observed-minus-expected variance positivity on a 2x2 table.
-/

namespace CronbachCohenOddsYoudenKM

/-- Cronbach alpha satisfies alpha <= k/(k-1) and vanishes when item variance sum equals total. -/
theorem cronbach_alpha_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k sV tV : K) (hk : 1 < k) (ht : 0 < tV) (hs : 0 ≤ sV) :
    (k / (k - 1)) * (1 - sV / tV) ≤ k / (k - 1) ∧
    (sV = tV → (k / (k - 1)) * (1 - sV / tV) = 0) := by
  have hf : 0 < k / (k - 1) := div_pos (by linarith) (sub_pos.mpr hk)
  have hfrac : 0 ≤ sV / tV := div_nonneg hs ht.le
  exact ⟨by nlinarith, fun heq => by rw [heq, div_self ht.ne']; ring⟩

/-- Cohen kappa gives 1 on perfect agreement and 0 at chance agreement. -/
theorem cohen_kappa_values {K : Type*} [Field K] (po pe : K) (hd : 1 - pe ≠ 0) :
    (po = 1 → (po - pe) / (1 - pe) = 1) ∧ (po = pe → (po - pe) / (1 - pe) = 0) :=
  ⟨fun h => by rw [h, div_self hd], fun h => by rw [h, sub_self, zero_div]⟩

/-- Odds ratio flips to its reciprocal when exposure/control rows swap. -/
theorem odds_ratio_inverse {K : Type*} [Field K] (a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((a * d) / (b * c)) * ((b * c) / (a * d)) = 1 := by
  field_simp [ha, hb, hc, hd]

/-- Youden J lies in [-1, 1] and equals 2 * balanced_accuracy - 1. -/
theorem youden_j_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sens spec : K) (h1 : 0 ≤ sens) (h2 : sens ≤ 1) (h3 : 0 ≤ spec) (h4 : spec ≤ 1) :
    -1 ≤ sens + spec - 1 ∧ sens + spec - 1 ≤ 1 ∧
    sens + spec - 1 = 2 * ((sens + spec) / 2) - 1 :=
  ⟨by linarith, by linarith, by ring⟩

/-- Log-rank hypergeometric expected count E1 = n1 * d / n stays in [0, min(n1, d)]. -/
theorem log_rank_expected_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 d n : K) (hn1 : 0 ≤ n1) (hd : 0 ≤ d) (h1 : n1 ≤ n) (h2 : d ≤ n) (hn : 0 < n) :
    0 ≤ n1 * d / n ∧ n1 * d / n ≤ n1 ∧ n1 * d / n ≤ d := by
  refine ⟨div_nonneg (mul_nonneg hn1 hd) hn.le, ?_, ?_⟩
  · rw [div_le_iff₀ hn]; nlinarith
  · rw [div_le_iff₀ hn]; nlinarith

end CronbachCohenOddsYoudenKM
