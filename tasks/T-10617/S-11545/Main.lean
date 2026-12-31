-- T-10617: Lean 4 parallel G6-orbit work conservation (ECDLP.R1014.H3)
-- For prime-order j = 0 CM curves, r - 1 = 6 * N6, so total parallel work
-- W = P * T_wall with W^2 >= N6 implies 6 * P^2 * T_wall^2 >= r - 1.
import Mathlib
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace ECDLP.R1014

/-- Parallel `G6`-orbit work conservation.

Let `P >= 1` processors each perform `T_wall` steps on the `N6 = (r - 1) / 6`
non-identity `G6`-orbits, with total work `W = P * T_wall` satisfying
`W^2 >= N6`.  For a prime-order `j = 0` CM curve we have `r % 6 = 1`, hence
`6 * N6 = r - 1`.  Multiplying `W^2 >= N6` by `6` yields
`6 * P^2 * T_wall^2 >= r - 1`. -/
theorem H3 {P T_wall N6 r : ℕ} (hP : 1 ≤ P) (hN6 : N6 = (r - 1) / 6)
    (hr : r % 6 = 1) (hwork : (P * T_wall) ^ 2 ≥ N6) :
    6 * P ^ 2 * T_wall ^ 2 ≥ r - 1 := by
  have hsq : P ^ 2 * T_wall ^ 2 = (P * T_wall) ^ 2 := by ring
  have h1 : P ^ 2 * T_wall ^ 2 ≥ N6 := by
    rw [hsq]
    exact hwork
  have h2 : 6 * (P ^ 2 * T_wall ^ 2) ≥ 6 * N6 := by
    exact Nat.mul_le_mul_left 6 h1
  have h3 : 6 * N6 = r - 1 := by
    have hdm : 6 ∣ (r - 1) := by omega
    calc
      6 * N6 = 6 * ((r - 1) / 6) := by rw [hN6]
      _ = r - 1 := by
        rw [Nat.mul_div_cancel' hdm]
  calc
    6 * P ^ 2 * T_wall ^ 2 = 6 * (P ^ 2 * T_wall ^ 2) := by ring
    _ ≥ 6 * N6 := h2
    _ = r - 1 := h3

/-- Universal closure of `ECDLP.R1014.H3` over all numerical parameters. -/
theorem main : ∀ (P T_wall N6 r : ℕ), 1 ≤ P → N6 = (r - 1) / 6 →
    r % 6 = 1 → (P * T_wall) ^ 2 ≥ N6 → 6 * P ^ 2 * T_wall ^ 2 ≥ r - 1 := by
  intro P T_wall N6 r hP hN6 hr hwork
  exact H3 hP hN6 hr hwork

end ECDLP.R1014
