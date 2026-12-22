import Mathlib.Tactic

/-!
# Huber Loss, Hinge Loss, Pinball Loss, Triplet Loss, and Smooth L1

Five machine-learning loss-function theorems:
1. Huber loss continuity at +-delta and nonnegativity.
2. Hinge loss nonnegativity and zero-iff-margin>=1.
3. Pinball quantile loss nonnegativity and median reduction |e|/2.
4. Triplet loss zero-iff-margin condition.
5. Smooth L1 upper bound |x| and value 1/2 at x = 1.
-/

namespace HuberHingePinballTripletSmoothL1

theorem huber_cont_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e d : K) (hd : 0 < d) :
    let h (x : K) := if |x| ≤ d then x ^ 2 / 2 else d * (|x| - d / 2)
    h d = d ^ 2 / 2 ∧ h (-d) = d ^ 2 / 2 ∧ 0 ≤ h e := by
  dsimp only
  refine ⟨by simp [abs_of_pos hd], by simp [abs_of_pos hd], ?_⟩
  split_ifs with hx
  · positivity
  · push_neg at hx
    have : 0 < |e| - d / 2 := by linarith
    positivity

theorem hinge_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : K) :
    0 ≤ max 0 (1 - m) ∧ (max 0 (1 - m) = 0 ↔ 1 ≤ m) := by
  refine ⟨le_max_left _ _, ⟨fun h => by linarith [le_trans (le_max_right 0 (1 - m)) h.le],
    fun hm => max_eq_left (by linarith)⟩⟩

theorem pinball_median {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q e : K) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ max (q * e) ((q - 1) * e) ∧ max ((1 / 2) * e) ((1 / 2 - 1) * e) = |e| / 2 := by
  constructor
  · rcases le_total 0 e with he | he
    · exact le_trans (mul_nonneg hq0 he) (le_max_left _ _)
    · exact le_trans (mul_nonneg_of_nonpos_of_nonpos (by linarith) he) (le_max_right _ _)
  · rcases le_total 0 e with he | he
    · rw [abs_of_nonneg he, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos he, max_eq_right (by linarith)]; ring

theorem triplet_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (dp dn m : K) : max 0 (dp - dn + m) = 0 ↔ dp + m ≤ dn :=
  ⟨fun h => by linarith [le_trans (le_max_right 0 (dp - dn + m)) h.le],
   fun h => max_eq_left (by linarith)⟩

theorem smooth_l1_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) :
    let s (u : K) := if |u| < 1 then u ^ 2 / 2 else |u| - 1 / 2
    0 ≤ s x ∧ s x ≤ |x| ∧ s 1 = 1 / 2 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · split_ifs with h
    · positivity
    · push_neg at h; linarith
  · split_ifs with h
    · have h0 : 0 ≤ |x| := abs_nonneg x
      rw [← sq_abs x]; nlinarith
    · linarith

end HuberHingePinballTripletSmoothL1
