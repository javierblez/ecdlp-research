import Mathlib.Tactic.Ring

namespace R215_1

/-- Denominator-cleared 2-of-n Shamir Lagrange interpolation identity over ℤ:
    (x2 - x1) * a0 = x2 * (a0 + a1 * x1) - x1 * (a0 + a1 * x2). -/
theorem shamir_lagrange_2pt (a0 a1 x1 x2 : ℤ) :
    (x2 - x1) * a0 = x2 * (a0 + a1 * x1) - x1 * (a0 + a1 * x2) := by
  ring

end R215_1
