import Mathlib.Tactic

/-!
# Fisher Exact Odds Ratio, Cochran Q, Friedman Test, Contrastive, and InfoNCE

Five categorical-testing and representation-learning theorems:
1. Fisher 2x2 odds ratio is transpose- and scale-invariant.
2. Cochran Q treatment sum of squares is nonnegative and vanishes iff all totals match mean.
3. Friedman statistic vanishes at equal ranks.
4. Contrastive margin loss max(0, m - d) vanishes iff m <= d.
5. InfoNCE positive probability lies in (0, 1) and strictly increases with positive score.
-/

namespace FisherExactCochranQFriedmanContrastiveInfoNCE

/-- Fisher 2x2 odds ratio is invariant under transpose and nonzero scaling. -/
theorem fisher_odds_ratio_inv {K : Type*} [Field K]
    (a b c d s : K) (hb : b ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) :
    (a * d) / (b * c) = (a * d) / (c * b) ∧
      ((s * a) * (s * d)) / ((s * b) * (s * c)) = (a * d) / (b * c) :=
  ⟨by ring, by field_simp [hb, hc, hs]⟩

/-- Cochran Q numerator sum is nonnegative and vanishes iff all totals equal mean. -/
theorem cochran_q_nonneg_zero {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (tot : ι → K) (mean : K) :
    0 ≤ ∑ i ∈ s, (tot i - mean) ^ 2 ∧
      (∑ i ∈ s, (tot i - mean) ^ 2 = 0 ↔ ∀ i ∈ s, tot i = mean) := by
  have hnn : ∀ i ∈ s, 0 ≤ (tot i - mean) ^ 2 := fun i _ => sq_nonneg _
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi)), fun h i hi => by simp [h i hi]⟩

/-- Friedman statistic vanishes identically at uniform average ranks. -/
theorem friedman_zero_at_tie {K : Type*} [Field K] [CharZero K]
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

/-- Contrastive margin loss max(0, m - d) is nonnegative and zero iff d >= m. -/
theorem contrastive_loss_zero {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (m d : K) :
    0 ≤ max 0 (m - d) ∧ (max 0 (m - d) = 0 ↔ m ≤ d) := by
  refine ⟨le_max_left _ _, ⟨fun h => by linarith [le_trans (le_max_right 0 (m - d)) h.le],
    fun h => max_eq_left (by linarith)⟩⟩

/-- InfoNCE positive probability lies in (0, 1) and increases in positive logit exponential. -/
theorem infonce_prob_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 neg : K) (hp1 : 0 < p1) (hlt : p1 < p2) (hneg : 0 < neg) :
    0 < p1 / (p1 + neg) ∧ p1 / (p1 + neg) < 1 ∧
      p1 / (p1 + neg) < p2 / (p2 + neg) := by
  have d1 : 0 < p1 + neg := by linarith
  have d2 : 0 < p2 + neg := by linarith
  refine ⟨div_pos hp1 d1, (div_lt_one d1).mpr (by linarith), ?_⟩
  rw [div_lt_div_iff₀ d1 d2]; nlinarith

end FisherExactCochranQFriedmanContrastiveInfoNCE
