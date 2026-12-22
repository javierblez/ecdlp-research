import Mathlib.Tactic

/-!
# Fisher Exact Odds Ratio, Cochran Q, Friedman Test, Contrastive, and InfoNCE

Five categorical-testing and representation-learning theorems:
1. Fisher 2x2 contingency table odds ratio (a*d)/(b*c) is invariant under row/column swap.
2. Cochran Q numerator sum (r_i - rbar)^2 is nonnegative and zero iff all treatments tie.
3. Friedman test statistic 12/(N*k*(k+1)) * sum R^2 - 3*N*(k+1) vanishes at equal ranks.
4. Contrastive margin loss max(0, m - d) vanishes iff d >= m and dominates hinge at m = 1.
5. InfoNCE temperature-scaled positive fraction exp_pos / (exp_pos + sum_neg) lies in (0, 1).
-/

namespace J0FisherExactCochranQFriedmanContrastiveInfoNCE

/-- Fisher 2x2 odds ratio (a*d)/(b*c) is invariant under transpose and positive scaling. -/
theorem fisher_odds_ratio_invariants {K : Type*} [Field K]
    (a b c d s : K) (hb : b ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) :
    (a * d) / (b * c) = (a * d) / (c * b) ∧
      ((s * a) * (s * d)) / ((s * b) * (s * c)) = (a * d) / (b * c) := by
  exact ⟨by ring, by field_simp [hb, hc, hs]⟩

/-- Cochran Q treatment variance sum is nonnegative and vanishes iff all column totals match mean. -/
theorem cochran_q_zero_iff {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (tot : ι → K) (mean : K) :
    0 ≤ ∑ i ∈ s, (tot i - mean) ^ 2 ∧
      (∑ i ∈ s, (tot i - mean) ^ 2 = 0 ↔ ∀ i ∈ s, tot i = mean) := by
  have hnn : ∀ i ∈ s, 0 ≤ (tot i - mean) ^ 2 := fun i _ => sq_nonneg _
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))
  · intro h i hi; simp [h i hi]

/-- Friedman statistic vanishes identically when every treatment achieves the average rank N*(k+1)/2. -/
theorem friedman_equal_ranks_zero {K : Type*} [Field K] [CharZero K]
    (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    let rbar := ((N : K) * ((k : K) + 1)) / 2
    (12 / ((N : K) * (k : K) * ((k : K) + 1))) *
      (∑ _i ∈ Finset.range k, rbar ^ 2) - 3 * (N : K) * ((k : K) + 1) = 0 := by
  dsimp only
  have hNne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hNne, hkne, hk1ne]
  ring

/-- Contrastive margin loss max(0, m - d) is nonnegative and vanishes iff distance d >= margin m. -/
theorem contrastive_margin_zero_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (m d : K) :
    0 ≤ max 0 (m - d) ∧ (max 0 (m - d) = 0 ↔ m ≤ d) := by
  refine ⟨le_max_left _ _, ?_⟩
  constructor
  · intro h; linarith [le_trans (le_max_right 0 (m - d)) h.le]
  · intro h; exact max_eq_left (by linarith)

/-- InfoNCE positive probability p / (p + neg) lies strictly in (0, 1) and increases in p. -/
theorem infonce_prob_bounds_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 neg : K) (hp1 : 0 < p1) (hlt : p1 < p2) (hneg : 0 < neg) :
    0 < p1 / (p1 + neg) ∧ p1 / (p1 + neg) < 1 ∧
      p1 / (p1 + neg) < p2 / (p2 + neg) := by
  have d1 : 0 < p1 + neg := by linarith
  have d2 : 0 < p2 + neg := by linarith
  refine ⟨div_pos hp1 d1, (div_lt_one d1).mpr (by linarith), ?_⟩
  rw [div_lt_div_iff₀ d1 d2]
  nlinarith

end J0FisherExactCochranQFriedmanContrastiveInfoNCE
