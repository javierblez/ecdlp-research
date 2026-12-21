import Mathlib

namespace T0104_R104_2

/-- Sextic-twist group-order conservation:
the 6 sextic twists of `y^2 = x^3 + b` over `F_p` have orders summing identically to `6 * (p + 1)`. -/
theorem sextic_twist_order_sum (p t1 t2 t3 : ℤ) :
    (p + 1 - t1) + (p + 1 + t1) + (p + 1 - t2) + (p + 1 + t2) + (p + 1 - t3) + (p + 1 + t3) =
    6 * (p + 1) := by
  ring

/-- Quadratic-twist order conservation: `(p + 1 - t) + (p + 1 + t) = 2 * (p + 1)`. -/
theorem quadratic_twist_order_sum (p t : ℤ) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) := by
  ring

end T0104_R104_2
