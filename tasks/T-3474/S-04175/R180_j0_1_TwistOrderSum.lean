import Mathlib.Tactic.Ring

namespace R180_j0_1

/-- Quadratic twist order sum: for any elliptic curve E over F_p with trace t and
    quadratic twist E' with trace -t, #E(F_p) + #E'(F_p) = 2 * (p + 1). -/
theorem j0_quadratic_twist_order_sum (p t : ℤ) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring

end R180_j0_1
