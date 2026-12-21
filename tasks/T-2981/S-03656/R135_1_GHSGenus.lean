import Mathlib.Tactic.Linarith

/-!
# R135.1: Exponential Growth of the GHS Artin-Schreier Weil-Descent Genus
For Frobenius orbit dimension `m >= 1`, the GHS genus `g(m) = 2^(m - 1)` satisfies
`g(m + 1) = 2 * g(m)` and `m <= 2^(m - 1)` for all `m >= 1`.
-/

theorem ghs_genus_exponential_growth (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m = 2 * 2 ^ (m - 1) ∧ m ≤ 2 ^ (m - 1) := by
  constructor
  · cases m with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  · induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ j =>
        have hj : 1 ≤ j + 1 := by omega
        have hih := ih hj
        simp only [Nat.add_sub_cancel] at hih ⊢
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        omega
