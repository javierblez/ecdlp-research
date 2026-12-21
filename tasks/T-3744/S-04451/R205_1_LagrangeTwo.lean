import Mathlib.Tactic.Ring

namespace R205_1

/-- Exact 2-of-n Shamir/FROST Lagrange secret reconstruction at x = 0 for f(x) = a0 + a1*x:
    x2 * f(x1) - x1 * f(x2) = (x2 - x1) * a0. -/
theorem frost_lagrange_two_reconstruct (a0 a1 x1 x2 : ℤ) :
    x2 * (a0 + a1 * x1) - x1 * (a0 + a1 * x2) = (x2 - x1) * a0 := by
  ring

end R205_1
