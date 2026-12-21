import Mathlib.Tactic.Linarith

/-!
# R137.2: Distinguished-Point Tail Overhead Bound (<= 10%)
If the total DP-tail overhead `M * D` satisfies `10 * (M * D) <= W_seq`, then
total parallel work `W_seq + M * D` is at most `1.1 * W_seq` (i.e. `10 * (W_seq + M * D) <= 11 * W_seq`).
-/

theorem pollard_dp_overhead_threshold
    (M D W_seq : ℕ)
    (hdp : 10 * (M * D) ≤ W_seq) :
    10 * (W_seq + M * D) ≤ 11 * W_seq := by
  omega
