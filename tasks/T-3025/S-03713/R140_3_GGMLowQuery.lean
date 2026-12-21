import Mathlib.Tactic.Linarith

/-!
# R140.3: Low-Query GGM Failure Upper Bound
If `q <= sqrt(r) / 2` (cleared form: `4 * q^2 <= r`), then `4 * (q * (q - 1)) <= r`,
proving Shoup's union-bound collision probability `q*(q-1)/(2*r)` is at most `1/8`.
-/

theorem ggm_low_query_failure_bound (q r : ℕ) (hq : 4 * q ^ 2 ≤ r) :
    4 * (q * (q - 1)) ≤ r := by
  have h1 : q * (q - 1) ≤ q ^ 2 := by
    cases q with
    | zero => simp
    | succ k =>
      have : k + 1 - 1 = k := by omega
      rw [this]; nlinarith
  omega
