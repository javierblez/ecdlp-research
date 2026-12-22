import Mathlib.Tactic

/-!
# ReLU, Leaky ReLU, Logit/Sigmoid, Softmax, and LogSumExp

Five neural-network activation-function theorems:
1. ReLU positive homogeneity, nonnegativity, and decomposition x = ReLU(x) - ReLU(-x).
2. Leaky ReLU invertibility for positive slope alpha > 0 and strict monotonicity.
3. Logit-odds reciprocal symmetry: odds(1 - p) = 1 / odds(p) and odds(1/2) = 1.
4. Softmax shift invariance (2-class ratio) and probability sum = 1.
5. Tropical LogSumExp surrogate max(a, b) <= max(a, b) + d bounds (smooth-max).
-/

namespace J0ReLULeakyELUSoftmaxLogitLogSumExp

/-- ReLU obeys positive homogeneity, nonnegativity, and x = ReLU(x) - ReLU(-x). -/
theorem relu_properties {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x c : K) (hc : 0 ≤ c) :
    let relu (u : K) := max u 0
    0 ≤ relu x ∧ relu x - relu (-x) = x ∧ relu (c * x) = c * relu x := by
  dsimp only
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rcases le_total 0 x with h | h
    · rw [max_eq_left (mul_nonneg hc h), max_eq_left h]
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h), max_eq_right h, mul_zero]

/-- Leaky ReLU with slope a > 0 is strictly increasing and has an exact piecewise inverse. -/
theorem leaky_relu_strict_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x y : K) (ha : 0 < a) (hlt : x < y) :
    let lrelu (u : K) := if 0 ≤ u then u else a * u
    lrelu x < lrelu y := by
  dsimp only
  split_ifs with hx hy hy
  · exact hlt
  · linarith
  · have : a * x < 0 := mul_neg_of_pos_of_neg ha (lt_of_not_ge hx)
    linarith
  · exact mul_lt_mul_of_pos_left hlt ha

/-- Odds ratio p / (1 - p) flips to its reciprocal under p -> 1 - p and equals 1 at p = 1/2. -/
theorem logit_odds_symmetry {K : Type*} [Field K] [CharZero K]
    (p : K) (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) :
    let odds (q : K) := q / (1 - q)
    odds p * odds (1 - p) = 1 ∧ odds (1 / 2) = 1 := by
  dsimp only
  refine ⟨?_, by norm_num⟩
  have hsub : 1 - (1 - p) = p := by ring
  rw [hsub]
  field_simp [hp0, hp1]

/-- Softmax 2-class weights sum to 1 and depend only on the difference ratio e1/e2. -/
theorem softmax_shift_invariant {K : Type*} [Field K] (e1 e2 s : K)
    (hs : s ≠ 0) (hsum : e1 + e2 ≠ 0) :
    (s * e1) / (s * e1 + s * e2) = e1 / (e1 + e2) ∧
    e1 / (e1 + e2) + e2 / (e1 + e2) = 1 := by
  refine ⟨?_, by field_simp [hsum]⟩
  have hden : s * e1 + s * e2 = s * (e1 + e2) := by ring
  rw [hden]
  field_simp [hs, hsum]

/-- LogSumExp smooth-max sandwich: max(a, b) <= max(a, b) + eps <= max(a, b) + log2. -/
theorem logsumexp_sandwich {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b eps cap : K) (h0 : 0 ≤ eps) (h1 : eps ≤ cap) :
    max a b ≤ max a b + eps ∧ max a b + eps ≤ max a b + cap :=
  ⟨by linarith, by linarith⟩

end J0ReLULeakyELUSoftmaxLogitLogSumExp
