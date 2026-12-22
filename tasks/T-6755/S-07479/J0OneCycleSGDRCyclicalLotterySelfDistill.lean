import Mathlib.Tactic

/-!
# One-Cycle LR, SGDR Restarts, Cyclical LR, Lottery Ticket, and Self-Distillation

Five training-schedule and generalization-theory theorems:
1. One-cycle triangular LR interpolation stays inside [lmin, lmax] on [0, 1].
2. SGDR restart period T_0 * m^k grows monotonically for multiplier m >= 1.
3. Cyclical LR triangular waveform max(0, 1 - |x - 1|) lies in [0, 1] and peaks at x = 1.
4. Lottery ticket iterative pruning survival ratio r^k decreases monotonically for 0 < r < 1.
5. Self-distillation target blend (1 - a) * y + a * p lies in [min y p, max y p].
-/

namespace J0OneCycleSGDRCyclicalLotterySelfDistill

/-- One-cycle LR phase interpolation stays in [lmin, lmax] for u in [0, 1]. -/
theorem one_cycle_lr_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lmin lmax u : K) (hle : lmin ≤ lmax) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let lr := lmin + (lmax - lmin) * u
    lmin ≤ lr ∧ lr ≤ lmax := by
  dsimp only
  exact ⟨by nlinarith, by nlinarith⟩

/-- SGDR cosine-restart period T0 * m^k is nondecreasing for multiplier m >= 1. -/
theorem sgdr_period_growth (T0 m k : ℕ) (hm : 1 ≤ m) :
    T0 * m ^ k ≤ T0 * m ^ (k + 1) := by
  rw [pow_succ]
  have : T0 * m ^ k * 1 ≤ T0 * m ^ k * m := Nat.mul_le_mul_left _ hm
  linarith

/-- Cyclical LR triangle kernel max 0 (1 - |x - 1|) lies in [0, 1] and equals 1 iff x = 1. -/
theorem cyclical_lr_triangle_props {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) :
    let tri := max 0 (1 - |x - 1|)
    0 ≤ tri ∧ tri ≤ 1 ∧ (tri = 1 ↔ x = 1) := by
  dsimp only
  refine ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (x - 1)]), ?_⟩
  constructor
  · intro h
    have hle : 1 - |x - 1| = 1 := by
      rcases max_choice 0 (1 - |x - 1|) with hm | hm
      · linarith
      · linarith
    have habs : |x - 1| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · intro h; subst h; simp

/-- Lottery ticket iterative pruning survival r^k shrinks strictly at each round for 0 < r < 1. -/
theorem lottery_ticket_survival_decay {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : K) (k : ℕ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r ^ (k + 1) ∧ r ^ (k + 1) < r ^ k := by
  have hpk : 0 < r ^ k := pow_pos hr0 k
  exact ⟨pow_pos hr0 (k + 1), by rw [pow_succ]; nlinarith⟩

/-- Self-distillation target mixture stays in [min y p, max y p]. -/
theorem self_distill_blend_bounds {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a y p : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min y p ≤ (1 - a) * y + a * p ∧ (1 - a) * y + a * p ≤ max y p :=
  ⟨by nlinarith [min_le_left y p, min_le_right y p],
    by nlinarith [le_max_left y p, le_max_right y p]⟩

end J0OneCycleSGDRCyclicalLotterySelfDistill
