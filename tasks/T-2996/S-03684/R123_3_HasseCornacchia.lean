import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Linarith

/-!
# R123.3: Hasse-Weil Trace Bound t^2 <= 4*p from Cornacchia's Norm Equation
For any j = 0 CM curve over F_p satisfying Cornacchia's equation `t^2 + 3 * s^2 = 4 * p`,
since `3 * s^2 >= 0`, we immediately obtain the Hasse-Weil bound `t^2 <= 4 * p`.
-/

theorem hasse_weil_from_cornacchia
    (p t s : ℤ) (hcorn : t ^ 2 + 3 * s ^ 2 = 4 * p) :
    t ^ 2 ≤ 4 * p := by
  have hs : 0 ≤ s ^ 2 := sq_nonneg s
  linarith
