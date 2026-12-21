import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R123.2: j = 0 Sextic-Twist Frobenius Trace Norm Identity
Given Cornacchia's norm equation `t^2 + 3 * s^2 = 4 * p` for a j = 0 CM curve over `F_p`,
the 3 sextic-twist trace pairs `t`, `(t + 3*s)/2`, `(t - 3*s)/2` satisfy
`4 * t^2 + (t + 3 * s)^2 + (t - 3 * s)^2 = 24 * p`.
-/

theorem j0_sextic_twist_trace_sum_sq
    {R : Type*} [CommRing R] (p t s : R)
    (hcorn : t ^ 2 + 3 * s ^ 2 = 4 * p) :
    4 * t ^ 2 + (t + 3 * s) ^ 2 + (t - 3 * s) ^ 2 = 24 * p := by
  calc 4 * t ^ 2 + (t + 3 * s) ^ 2 + (t - 3 * s) ^ 2
      = 6 * (t ^ 2 + 3 * s ^ 2) := by ring
    _ = 6 * (4 * p) := by rw [hcorn]
    _ = 24 * p := by ring
