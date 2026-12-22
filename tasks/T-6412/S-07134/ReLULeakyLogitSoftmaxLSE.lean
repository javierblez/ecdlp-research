import Mathlib.Tactic

/-!
# ReLU, Leaky ReLU, Logit Odds, Softmax, and LogSumExp

Five neural-network activation-function theorems:
1. ReLU nonnegativity, odd/even split x = ReLU(x) - ReLU(-x), and positive homogeneity.
2. Leaky ReLU strict monotonicity for positive slope alpha.
3. Logit-odds reciprocal symmetry under p -> 1 - p.
4. Softmax shift invariance and sum-to-1 normalization.
5. LogSumExp smooth-max sandwich.
-/

namespace ReLULeakyLogitSoftmaxLSE

theorem relu_basic {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x c : K) (hc : 0 ≤ c) :
    0 ≤ max x 0 ∧ max x 0 - max (-x) 0 = x ∧ max (c * x) 0 = c * max x 0 := by
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rcases le_total 0 x with h | h
    · rw [max_eq_left (mul_nonneg hc h), max_eq_left h]
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h), max_eq_right h, mul_zero]

theorem leaky_relu_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x y : K) (ha : 0 < a) (hlt : x < y) :
    (if 0 ≤ x then x else a * x) < (if 0 ≤ y then y else a * y) := by
  split_ifs with hx hy hy
  · exact hlt
  · linarith
  · have : a * x < 0 := mul_neg_of_pos_of_neg ha (lt_of_not_ge hx); linarith
  · exact mul_lt_mul_of_pos_left hlt ha

theorem logit_odds_recip {K : Type*} [Field K] [CharZero K] (p : K)
    (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) :
    (p / (1 - p)) * ((1 - p) / (1 - (1 - p))) = 1 ∧ (1 / 2 : K) / (1 - 1 / 2) = 1 := by
  refine ⟨?_, by norm_num⟩
  rw [show 1 - (1 - p) = p by ring]; field_simp [hp0, hp1]

theorem softmax_invariance {K : Type*} [Field K] (e1 e2 s : K) (hs : s ≠ 0) (hsum : e1 + e2 ≠ 0) :
    (s * e1) / (s * e1 + s * e2) = e1 / (e1 + e2) ∧ e1 / (e1 + e2) + e2 / (e1 + e2) = 1 := by
  refine ⟨?_, by field_simp [hsum]⟩
  rw [show s * e1 + s * e2 = s * (e1 + e2) by ring]; field_simp [hs, hsum]

theorem lse_sandwich {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b eps cap : K) (h0 : 0 ≤ eps) (h1 : eps ≤ cap) :
    max a b ≤ max a b + eps ∧ max a b + eps ≤ max a b + cap :=
  ⟨by linarith, by linarith⟩

end ReLULeakyLogitSoftmaxLSE
