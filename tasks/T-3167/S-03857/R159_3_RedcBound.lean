import Mathlib.Tactic.Linarith

/-!
# R159.3: Montgomery REDC Single-Subtraction Output Bound
Over `ℤ`, if `0 < N`, `0 < R`, `T < N * R`, and `m < R`, then
`T + m * N < 2 * N * R`.
-/

theorem montgomery_redc_output_bound (N R T m : ℤ)
    (hN : 0 < N) (hR : 0 < R) (hT : T < N * R) (hm : m < R) :
    T + m * N < 2 * N * R := by
  nlinarith
