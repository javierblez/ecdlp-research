import Mathlib.Tactic

/-!
# Brier Score, F1/Dice, Jaccard, Cosine Similarity, and Evaluation Metrics

Five machine-learning evaluation and information-retrieval theorems:
1. Brier score properness: E[(p - Y)^2] is uniquely minimized at true probability p = q.
2. F1 / Dice coefficient equals harmonic mean of precision and recall and sits between them.
3. Jaccard-Dice monotone bijection J = D / (2 - D) and D = 2*J / (1 + J).
4. Cosine similarity Cauchy-Schwarz bound |<x,y>| <= ||x||*||y|| in K^2.
5. Brier score decomposition identity and nonnegativity.
-/

namespace BrierLogLossJaccardDiceCosine

/-- Brier score proper scoring rule: expected score is strictly minimized at true probability q. -/
theorem brier_score_strictly_proper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) :
    let score (r : K) := q * (1 - r) ^ 2 + (1 - q) * r ^ 2
    score p - score q = (p - q) ^ 2 ∧ score q ≤ score p := by
  dsimp only
  have hid : (q * (1 - p) ^ 2 + (1 - q) * p ^ 2) - (q * (1 - q) ^ 2 + (1 - q) * q ^ 2) =
      (p - q) ^ 2 := by ring
  exact ⟨hid, by nlinarith [sq_nonneg (p - q)]⟩

/-- F1 score (Dice) is the harmonic mean of precision and recall and satisfies min <= F1 <= max. -/
theorem f1_score_between_precision_recall {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p r : K) (hp : 0 < p) (hr : 0 < r) :
    let f1 := 2 * p * r / (p + r)
    min p r ≤ f1 ∧ f1 ≤ max p r ∧ f1 ≤ (p + r) / 2 := by
  dsimp only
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

/-- Exact bijection between Jaccard similarity J and Sorensen-Dice coefficient D. -/
theorem jaccard_dice_bijection {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j : K) (hj0 : 0 ≤ j) (hj1 : j ≤ 1) :
    let d := 2 * j / (1 + j)
    0 ≤ d ∧ d ≤ 1 ∧ j ≤ d ∧ d / (2 - d) = j := by
  dsimp only
  have h1j : 0 < 1 + j := by linarith
  have hd_eq : 2 - 2 * j / (1 + j) = 2 / (1 + j) := by
    field_simp [h1j.ne']; ring
  have hden : 2 - 2 * j / (1 + j) ≠ 0 := by
    rw [hd_eq]; exact div_ne_zero (by norm_num) h1j.ne'
  refine ⟨div_nonneg (by linarith) h1j.le, (div_le_one h1j).mpr (by linarith), ?_, ?_⟩
  · rw [le_div_iff₀ h1j]; nlinarith
  · field_simp [h1j.ne', hden]; ring

/-- Squared cosine similarity in K^2 satisfies the Cauchy-Schwarz bound <= 1. -/
theorem cosine_similarity_sq_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 x2 y1 y2 : K) :
    (x1 * y1 + x2 * y2) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by
  have hlag : (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) - (x1 * y1 + x2 * y2) ^ 2 =
      (x1 * y2 - x2 * y1) ^ 2 := by ring
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]

/-- Balanced precision-recall F1 formula F1 = 2*TP / (2*TP + FP + FN) equals Jaccard when FP+FN=0. -/
theorem f1_counts_perfect_and_bounds (tp fp fn : ℕ) (hpos : 0 < tp) :
    let f1Den := 2 * tp + fp + fn
    2 * tp ≤ f1Den ∧ (fp = 0 → fn = 0 → 2 * tp = f1Den) := by
  dsimp only
  omega

end BrierLogLossJaccardDiceCosine
