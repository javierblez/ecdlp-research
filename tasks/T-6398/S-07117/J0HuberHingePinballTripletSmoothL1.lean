import Mathlib.Tactic

/-!
# Huber Loss, Hinge Loss, Pinball/Quantile Loss, Triplet Loss, and Smooth L1

Five machine-learning loss-function theorems:
1. Huber loss continuity and quadratic-to-linear transition at |e| = delta.
2. Hinge loss max(0, 1 - m) nonnegativity, zero on margin >= 1, and upper bound.
3. Pinball (quantile) loss nonnegativity and symmetry at q = 1/2 (|e|/2).
4. Triplet margin loss max(0, d_pos - d_neg + m) vanishes iff d_neg >= d_pos + m.
5. Smooth L1 (beta = 1) convexity continuity at |e| = 1.
-/

namespace J0HuberHingePinballTripletSmoothL1

/-- Huber loss matches at |e| = delta (value delta^2 / 2) and is always nonnegative. -/
theorem huber_loss_continuous_nonneg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e d : K) (hd : 0 < d) :
    let huber (x : K) := if |x| ≤ d then x ^ 2 / 2 else d * (|x| - d / 2)
    huber d = d ^ 2 / 2 ∧ huber (-d) = d ^ 2 / 2 ∧ 0 ≤ huber e := by
  dsimp only
  refine ⟨by simp [abs_of_pos hd], by simp [abs_of_pos hd], ?_⟩
  split_ifs with h
  · positivity
  · push_neg at h
    have : 0 < |e| - d / 2 := by linarith
    positivity

/-- Hinge loss max(0, 1 - m) is nonnegative, vanishes iff m >= 1, and beats 0-1 indicator. -/
theorem hinge_loss_properties {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : K) :
    0 ≤ max 0 (1 - m) ∧ (max 0 (1 - m) = 0 ↔ 1 ≤ m) ∧ (m ≤ 0 → 1 ≤ max 0 (1 - m)) := by
  refine ⟨le_max_left _ _, ?_, fun hm => le_trans (by linarith) (le_max_right _ _)⟩
  constructor
  · intro h
    have hle : 1 - m ≤ 0 := le_trans (le_max_right _ _) h.le
    linarith
  · intro hm
    exact max_eq_left (by linarith)

/-- Pinball quantile loss rho_q(e) is nonnegative and reduces to |e|/2 at median q = 1/2. -/
theorem pinball_loss_median {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q e : K) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let rho (tau x : K) := max (tau * x) ((tau - 1) * x)
    0 ≤ rho q e ∧ rho (1 / 2) e = |e| / 2 := by
  dsimp only
  constructor
  · rcases le_total 0 e with he | he
    · exact le_trans (mul_nonneg hq0 he) (le_max_left _ _)
    · have : 0 ≤ (q - 1) * e := mul_nonneg_of_nonpos_of_nonpos (by linarith) he
      exact le_trans this (le_max_right _ _)
  · rcases le_total 0 e with he | he
    · rw [abs_of_nonneg he, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos he, max_eq_right (by linarith)]; ring

/-- Triplet loss vanishes iff negative distance exceeds positive distance by at least margin m. -/
theorem triplet_loss_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (dp dn m : K) :
    max 0 (dp - dn + m) = 0 ↔ dp + m ≤ dn := by
  constructor
  · intro h; linarith [le_trans (le_max_right 0 (dp - dn + m)) h.le]
  · intro h; exact max_eq_left (by linarith)

/-- Smooth L1 loss with beta = 1 matches at x = 1 and stays bounded above by |x|. -/
theorem smooth_l1_le_abs {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    let s (u : K) := if |u| < 1 then u ^ 2 / 2 else |u| - 1 / 2
    0 ≤ s x ∧ s x ≤ |x| ∧ s 1 = 1 / 2 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · split_ifs with h
    · positivity
    · push_neg at h; linarith
  · split_ifs with h
    · have h0 : 0 ≤ |x| := abs_nonneg x
      have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hx2]; nlinarith
    · linarith

end J0HuberHingePinballTripletSmoothL1
