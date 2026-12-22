import Mathlib.Tactic

/-!
# One-Cycle LR, SGDR Restarts, Cyclical LR, Lottery Ticket, and Self-Distillation

Five training-schedule and generalization-theory theorems:
1. One-cycle LR phase bounds.
2. SGDR restart period growth.
3. Cyclical LR triangle kernel properties.
4. Lottery ticket pruning survival decay.
5. Self-distillation target mixture bounds.
-/

namespace OneCycleSGDRCyclicalLotterySelfDistill

theorem one_cycle_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (lmin lmax u : K) (hle : lmin ≤ lmax) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    lmin ≤ lmin + (lmax - lmin) * u ∧ lmin + (lmax - lmin) * u ≤ lmax :=
  ⟨by nlinarith, by nlinarith⟩

theorem sgdr_growth (T0 m k : ℕ) (hm : 1 ≤ m) :
    T0 * m ^ k ≤ T0 * m ^ (k + 1) := by
  rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (T0 * m ^ k) hm]

theorem cyclical_triangle {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) :
    let tri := max 0 (1 - |x - 1|)
    0 ≤ tri ∧ tri ≤ 1 ∧ (tri = 1 ↔ x = 1) := by
  dsimp only
  refine ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (x - 1)]), ?_⟩
  constructor
  · intro h
    have habs : |x - 1| = 0 := by rcases max_choice 0 (1 - |x - 1|) with hm | hm <;> linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · intro h; subst h; simp

theorem lottery_decay {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : K) (k : ℕ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r ^ (k + 1) ∧ r ^ (k + 1) < r ^ k :=
  ⟨pow_pos hr0 (k + 1), by rw [pow_succ]; nlinarith [pow_pos hr0 k]⟩

theorem self_distill_range {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a y p : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min y p ≤ (1 - a) * y + a * p ∧ (1 - a) * y + a * p ≤ max y p :=
  ⟨by nlinarith [min_le_left y p, min_le_right y p],
    by nlinarith [le_max_left y p, le_max_right y p]⟩

end OneCycleSGDRCyclicalLotterySelfDistill
