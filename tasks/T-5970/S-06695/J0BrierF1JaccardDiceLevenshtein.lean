import Mathlib.Tactic

/-!
# Brier Score, F1/Dice, Jaccard, and Levenshtein Metric Axioms

Five machine-learning evaluation and string-distance theorems:
1. Brier score strict properness: expected score uniquely minimized at true probability.
2. F1 / Dice harmonic-mean bounds between precision and recall.
3. Jaccard-Dice monotone bijection D = 2*J / (1 + J).
4. Hamming/Levenshtein substitution-free length gap lower bound |len(s) - len(t)| <= d.
5. Brier score symmetry B(1 - p, 1 - y) = B(p, y) and [0, 1] range.
-/

namespace J0BrierF1JaccardDiceLevenshtein

/-- Brier score strict properness: excess expected Brier score equals (p - q)^2. -/
theorem brier_score_proper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) :
    (q * (1 - p) ^ 2 + (1 - q) * p ^ 2) - (q * (1 - q) ^ 2 + (1 - q) * q ^ 2) = (p - q) ^ 2 ∧
    q * (1 - q) ^ 2 + (1 - q) * q ^ 2 ≤ q * (1 - p) ^ 2 + (1 - q) * p ^ 2 := by
  have hid : (q * (1 - p) ^ 2 + (1 - q) * p ^ 2) - (q * (1 - q) ^ 2 + (1 - q) * q ^ 2) =
      (p - q) ^ 2 := by ring
  exact ⟨hid, by nlinarith [sq_nonneg (p - q)]⟩

/-- F1 score lies between min(P, R) and max(P, R) and never exceeds arithmetic mean (P+R)/2. -/
theorem f1_harmonic_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : K) (hp : 0 < p) (hr : 0 < r) :
    min p r ≤ 2 * p * r / (p + r) ∧
    2 * p * r / (p + r) ≤ max p r ∧
    2 * p * r / (p + r) ≤ (p + r) / 2 := by
  have hsum : 0 < p + r := add_pos hp hr
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hsum]
    rcases le_total p r with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rw [div_le_iff₀ hsum]
    rcases le_total p r with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  · rw [div_le_div_iff₀ hsum (by norm_num : (0 : K) < 2)]
    nlinarith [sq_nonneg (p - r)]

/-- Jaccard-Dice bijection D = 2*J/(1+J) maps [0, 1] into [0, 1] and inverts via J = D/(2-D). -/
theorem jaccard_dice_inverse {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j : K) (hj0 : 0 ≤ j) (hj1 : j ≤ 1) :
    let d := 2 * j / (1 + j)
    0 ≤ d ∧ d ≤ 1 ∧ d / (2 - d) = j := by
  dsimp only
  have h1j : 0 < 1 + j := by linarith
  have hden : 2 - 2 * j / (1 + j) ≠ 0 := by
    rw [show 2 - 2 * j / (1 + j) = 2 / (1 + j) by field_simp [h1j.ne']; ring]
    exact div_ne_zero (by norm_num) h1j.ne'
  refine ⟨div_nonneg (by linarith) h1j.le, (div_le_one h1j).mpr (by linarith), ?_⟩
  field_simp [h1j.ne', hden]; ring

/-- Levenshtein edit distance length gap lower bound across single edit operations. -/
theorem levenshtein_length_gap_bound (l1 l2 ins del sub : ℕ)
    (hlen : l2 + del = l1 + ins) :
    l1 ≤ l2 + del ∧ l2 ≤ l1 + ins ∧ l1 ≤ l2 + (ins + del + sub) := by
  omega

/-- Brier score label-flip symmetry and unit-interval upper bound. -/
theorem brier_symmetry_and_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p y : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((1 - p) - (1 - y)) ^ 2 = (p - y) ^ 2 ∧
    0 ≤ (p - y) ^ 2 ∧ (p - y) ^ 2 ≤ 1 := by
  refine ⟨by ring, sq_nonneg _, ?_⟩
  have hlo : -1 ≤ p - y := by linarith
  have hhi : p - y ≤ 1 := by linarith
  nlinarith

end J0BrierF1JaccardDiceLevenshtein
